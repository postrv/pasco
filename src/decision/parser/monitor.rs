//! Bounded, total tables. An owner row describes authority and one
//! successor on hold. A proposal can only supply actions for that row.
use super::{Action, BTreeMap, Choice, Node, Parser, Res, Rule, Signal, Spec, diagnostic};
use crate::decision::temporal::signalbook::Composition;

const MAX_STATES: usize = 64;

struct Reference {
    start: usize,
    name: String,
}

struct Transition {
    mask: u8,
    target: Option<Reference>,
}

impl Parser<'_> {
    fn action(&mut self) -> Res<Action> {
        let action = match self.peek() {
            "hold" => Action::Hold,
            "advance" => Action::Advance,
            "rollback" => Action::Rollback,
            "pause" => Action::Pause,
            _ => return Err(self.err("expected hold, advance, rollback or pause")),
        };
        self.pos += 1;
        Ok(action)
    }

    fn reference(&mut self) -> Res<Reference> {
        Ok(Reference {
            start: self.start(),
            name: self.name()?,
        })
    }

    fn transition(&mut self, signal: Signal) -> Res<Transition> {
        let multiple = self.eat("allow");
        if !multiple {
            self.expect("require")?;
        }
        let mut mask = self.action()?.bit();
        if multiple {
            self.expect(",")?;
            loop {
                let start = self.start();
                let bit = self.action()?.bit();
                if mask & bit != 0 {
                    return Err(diagnostic(self.source, start, "duplicate permitted action"));
                }
                mask |= bit;
                if !self.eat(",") {
                    break;
                }
            }
        }
        if signal == Signal::Inconclusive && mask != Action::Pause.bit() {
            return Err(self.err("inconclusive must require pause"));
        }
        let target = if mask & Action::Hold.bit() != 0 {
            self.expect("goto")?;
            Some(self.reference()?)
        } else if self.peek() == "goto" {
            return Err(self.err("only hold may have a successor"));
        } else {
            None
        };
        Ok(Transition { mask, target })
    }

    fn choice(&mut self, _: Signal) -> Res<Choice> {
        let regular = self.action()?;
        // Omission retains the regular action. An unsafe hold at the
        // deadline must reach the checker and produce a counterexample.
        let deadline = if self.eat("deadline") {
            self.action()?
        } else {
            regular
        };
        Ok(Choice { regular, deadline })
    }

    fn states<T>(
        &mut self,
        parse: fn(&mut Self, Signal) -> Res<T>,
    ) -> Res<BTreeMap<String, [T; 3]>> {
        let mut states = BTreeMap::new();
        while self.eat("state") {
            let name = self.name()?;
            if states.len() >= MAX_STATES || states.contains_key(&name) {
                return Err(self.err("expected at most 64 distinct states"));
            }
            self.expect("{")?;
            let (mut healthy, mut failed, mut inconclusive) = (None, None, None);
            while self.peek() != "}" {
                let (signal, slot) = match self.peek() {
                    "healthy" => (Signal::Healthy, &mut healthy),
                    "failed" => (Signal::Failed, &mut failed),
                    "inconclusive" => (Signal::Inconclusive, &mut inconclusive),
                    _ => return Err(self.err("expected healthy, failed or inconclusive")),
                };
                if slot.is_some() {
                    return Err(self.err("duplicate signal in state"));
                }
                self.pos += 1;
                *slot = Some(parse(self, signal)?);
                self.eat(";");
            }
            let (Some(h), Some(f), Some(i)) = (healthy, failed, inconclusive) else {
                return Err(self.err("each state needs healthy, failed and inconclusive"));
            };
            self.expect("}")?;
            self.eat(";");
            states.insert(name, [h, f, i]);
        }
        if states.is_empty() {
            return Err(self.err("expected a state"));
        }
        Ok(states)
    }

    fn header(&mut self, kind: &str) -> Res<(String, String, String, bool)> {
        self.expect(kind)?;
        let name = self.name()?;
        self.expect("{")?;
        self.expect("sensor")?;
        let recipient = self.name()?;
        let output = self.name()?;
        self.expect("failed_when")?;
        let failed_when = self.eat("true");
        if !failed_when {
            self.expect("false")?;
        }
        self.eat(";");
        Ok((name, recipient, output, failed_when))
    }

    pub(super) fn composition(&mut self) -> Res<Spec> {
        let (name, recipient, output, failed_when) = self.header("compose")?;
        self.expect("streak")?;
        self.expect("healthy")?;
        let minimum = self.bounded(MAX_STATES)? as u8;
        self.expect("to")?;
        let maximum = self.bounded(MAX_STATES)? as u8;
        self.expect("failed")?;
        let failures = self.bounded(MAX_STATES)? as u8;
        self.eat(";");
        self.expect("deadline")?;
        let ticks = self.bounded(256)?;
        let holds = ticks
            .checked_sub(1)
            .ok_or_else(|| self.err("deadline requires at least one tick"))?
            as u8;
        self.expect("ticks")?;
        self.eat(";");
        self.expect("work")?;
        self.expect("<=")?;
        let work = self.literal(false)?;
        self.eat(";");
        self.expect("effects")?;
        if self.name()? != recipient {
            return Err(self.err("effects require the same recipient as the sensor"));
        }
        self.expect("{")?;
        let mut actions = Vec::with_capacity(3);
        loop {
            if actions.len() == 3 {
                return Err(self.err("expected at most three terminal actions"));
            }
            actions.push(self.action()?);
            if !self.eat(",") {
                break;
            }
        }
        self.expect("}")?;
        self.eat(";");
        self.expect("}")?;
        let recipe = Composition::new(minimum, maximum, failures, work, &actions)
            .map_err(|message| self.err(message))?;
        let (initial, nodes) = recipe.nodes().map_err(|msg| self.err(msg))?;
        Ok(Spec {
            name,
            recipient,
            output,
            failed_when,
            holds,
            initial,
            nodes,
            composition: Some(recipe),
        })
    }

    pub(super) fn monitor_spec(&mut self) -> Res<Spec> {
        let (name, recipient, output, failed_when) = self.header("monitor")?;
        self.expect("holds")?;
        let holds = self.bounded(u8::MAX as usize)? as u8;
        self.eat(";");
        self.expect("initial")?;
        let initial = self.reference()?;
        self.eat(";");
        let states = self.states(Self::transition)?;
        self.expect("}")?;

        // Deterministic node IDs allow forward edges. Declaration order
        // and the strategy's spelling of its own name have no authority.
        let ids: BTreeMap<_, _> = states
            .keys()
            .cloned()
            .enumerate()
            .map(|(index, name)| (name, index as u8))
            .collect();
        let resolve = |r: Reference| {
            ids.get(&r.name).copied().ok_or_else(|| {
                diagnostic(self.source, r.start, &format!("unknown state '{}'", r.name))
            })
        };
        let initial = resolve(initial)?;
        let rule = |t: Transition| -> Res<Rule> {
            Ok(Rule {
                mask: t.mask,
                next: t.target.map(resolve).transpose()?,
            })
        };
        let mut nodes = Vec::with_capacity(states.len());
        for (name, [h, f, i]) in states {
            nodes.push(Node {
                name,
                rules: [rule(h)?, rule(f)?, rule(i)?],
            });
        }
        Ok(Spec {
            name,
            recipient,
            output,
            failed_when,
            holds,
            initial,
            nodes,
            composition: None,
        })
    }

    pub(super) fn strategy_body(&mut self, spec: &Spec) -> Res<Vec<[Choice; 3]>> {
        self.expect("strategy")?;
        self.name()?;
        self.expect("{")?;
        if self.eat("advance") {
            self.expect("after")?;
            let threshold = self.bounded(MAX_STATES)? as u8;
            self.eat(";");
            self.expect("}")?;
            let recipe = spec
                .composition
                .as_ref()
                .ok_or_else(|| self.err("advance after requires a composed streak policy"))?;
            return recipe.choices(threshold).map_err(|msg| self.err(msg));
        }
        let mut states = self.states(Self::choice)?;
        self.expect("}")?;
        let mut choices = Vec::with_capacity(spec.nodes.len());
        for node in &spec.nodes {
            let row = states
                .remove(&node.name)
                .ok_or_else(|| self.err(&format!("strategy missing state '{}'", node.name)))?;
            choices.push(row);
        }
        if let Some(name) = states.keys().next() {
            return Err(self.err(&format!("unknown strategy state '{name}'")));
        }
        Ok(choices)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Decision, strategy};
    fn monitor(source: &str) -> Res<(Decision, Spec)> {
        let (sensor, spec) = Decision::checked_sensor(source).map_err(|r| r.message)?;
        Ok((sensor, spec.ok_or("missing monitor")?.0))
    }
    use super::*;

    const LAW: &str = include_str!("../../../examples/canary.law.pasco");
    const COUNT: &str = include_str!("../../../examples/canary.impl.pasco");
    const FAST: &str = include_str!("../../../examples/fast.strategy.pasco");
    const SLOW: &str = include_str!("../../../examples/slow.strategy.pasco");
    const FORGETFUL: &str = include_str!("../../../examples/forgetful.strategy.pasco");

    #[test]
    fn temporal_parse_validates_the_entire_sensor_and_preserves_its_identity() {
        assert!(Decision::compile(LAW).is_err());
        let ordinary = LAW.split_once("monitor Canary").unwrap().0;
        assert!(monitor(ordinary).is_err());
        let (decision, spec) = monitor(LAW).unwrap();
        let compiled = Decision::compile(ordinary).unwrap();
        assert_eq!(compiled.contract_id(), decision.contract_id());
        assert_eq!(decision.cost().work, 160);
        assert_eq!(decision.with_impl(COUNT).unwrap().cost().work, 4);
        assert_eq!(spec.holds, 5);
        assert!(spec.failed_when);
        assert_eq!(spec.nodes[spec.initial as usize].name, "fresh");
        assert_eq!(spec.nodes.len(), 6);
        for law in [
            LAW.replace("fuel <= 160", "fuel <= 159"),
            LAW.replace("verify <= 2000", "verify <= 1"),
            LAW.replace("observe breach", "observe true"),
            LAW.replace(
                "law breach",
                "theory Broken { law = true implement = false } law breach",
            ),
            format!("{LAW}\n{COUNT}"),
            format!("{LAW}\n{FAST}"),
        ] {
            assert!(monitor(&law).is_err(), "{law}");
        }
    }

    #[test]
    fn owner_tables_have_explicit_signals_edges_and_authority() {
        for (from, to) in [
            ("state four", "state one"),
            ("initial fresh", "initial missing"),
            ("goto one", "goto missing"),
            ("goto one", ""),
            ("require advance", "require advance goto fresh"),
            ("require advance", "require hold, advance goto two"),
            ("allow hold, advance", "allow hold"),
            ("allow hold, advance", "allow advance, hold, advance"),
            (
                "inconclusive require pause",
                "inconclusive require hold goto one",
            ),
            (
                "inconclusive require pause",
                "inconclusive allow pause, rollback",
            ),
            ("inconclusive require pause", ""),
            ("inconclusive require pause", "failed require rollback"),
            ("healthy require hold", "missing require hold"),
            ("require rollback", "require restart"),
            ("failed_when true", "failed_when 1"),
            ("holds 5", "holds 256"),
            ("holds 5", "holds 5ms"),
            ("holds 5", "holds 18446744073709551616"),
        ] {
            let law = LAW.replacen(from, to, 1);
            assert_ne!(law, LAW);
            assert!(
                monitor(&law).is_err(),
                "accepted '{to}' in place of '{from}'"
            );
        }
        let unresolved = LAW.replacen("goto one", "goto missing", 1);
        let err = monitor(&unresolved).unwrap_err();
        assert!(err.contains(&format!("byte {}", unresolved.find("missing").unwrap())));
        assert!(err.contains("unknown state 'missing'"));
    }

    #[test]
    fn strategies_supply_actions_only_on_every_named_row() {
        let (_, spec) = monitor(LAW).unwrap();
        for (from, to) in [
            ("state one", "state two"),
            ("state two", "state private"),
            ("healthy hold", "healthy hold goto red"),
            ("healthy hold", "healthy require hold"),
            ("healthy hold", "healthy read"),
            ("deadline pause", "deadline pause deadline hold"),
            ("inconclusive pause", "healthy pause"),
            ("inconclusive pause", ""),
            ("inconclusive pause", "inconclusive pause; other pause"),
            ("state fresh", "holds 500 state fresh"),
            ("state fresh", "sensor private value state fresh"),
        ] {
            let source = FAST.replacen(from, to, 1);
            assert_ne!(source, FAST);
            assert!(
                strategy(&source, &spec).is_err(),
                "accepted '{to}' in place of '{from}'"
            );
        }
        let extra = FAST.replace(
            "state fresh",
            "state spare { healthy hold failed rollback inconclusive pause } state fresh",
        );
        assert!(strategy(&extra, &spec).is_err());
        assert!(strategy(&format!("{FAST}\n{COUNT}"), &spec).is_err());
        let fast = strategy(FAST, &spec).unwrap();
        let slow = strategy(SLOW, &spec).unwrap();
        // A well-formed but unsafe choice must reach the checker unchanged.
        let bad = strategy(FORGETFUL, &spec).unwrap();
        let index = |name| spec.nodes.iter().position(|n| n.name == name).unwrap();
        let two = index("two");
        let red = index("red");
        assert_eq!(fast[two][0].regular, Action::Advance);
        assert_eq!(fast[two][0].deadline, Action::Advance);
        assert_eq!(slow[two][0].regular, Action::Hold);
        assert_eq!(slow[two][0].deadline, Action::Pause);
        assert_eq!(slow[red][1].regular, Action::Rollback);
        assert_eq!(bad[red][1].regular, Action::Hold);
        let missing_deadline = strategy(&FAST.replace(" deadline pause", ""), &spec).unwrap();
        assert_eq!(missing_deadline[red][0].deadline, Action::Hold);
    }

    #[test]
    fn state_count_limits_forward_edges_and_canonical_order() {
        let sensor = LAW
            .split_once("monitor Canary")
            .unwrap()
            .0
            .replace("budget 6", "budget 256");
        let source = |n: usize, holds: u16| {
            let mut law = format!(
                "{sensor} monitor M {{ sensor release breach failed_when false; holds {holds}; initial s0;"
            );
            for i in (0..n).rev() {
                law.push_str(&format!("state s{i} {{ inconclusive require pause; failed require rollback; healthy require hold goto s0; }};"));
            }
            law + "}"
        };
        let (_, spec) = monitor(&source(64, 255)).unwrap();
        assert_eq!(spec.nodes.len(), 64);
        assert_eq!(spec.holds, 255);
        assert!(!spec.failed_when);
        assert_eq!(spec.initial, 0);
        assert!(
            spec.nodes
                .windows(2)
                .all(|nodes| nodes[0].name < nodes[1].name)
        );
        assert!(spec.nodes.iter().all(|node| node.rules[0].next == Some(0)));
        assert_eq!(monitor(&source(1, 0)).unwrap().1.holds, 0);
        assert!(monitor(&source(0, 1)).is_err());
        assert!(monitor(&source(65, 1)).is_err());
    }

    #[test]
    fn bounded_input_includes_suffix_and_all_truncations_fail() {
        let (_, spec) = monitor(LAW).unwrap();
        for t in Parser::new(LAW).unwrap().tokens {
            assert!(monitor(&LAW[..t.start]).is_err());
        }
        for t in Parser::new(FAST).unwrap().tokens {
            assert!(strategy(&FAST[..t.start], &spec).is_err());
        }
        let source = format!("{LAW}#{}", "x".repeat(crate::frontend::MAX_SOURCE));
        assert!(monitor(&source).unwrap_err().contains("64 KiB"));
        let source = format!("{LAW} {}", "more ".repeat(4000));
        assert!(monitor(&source).unwrap_err().contains("4096 tokens"));
        assert!(
            strategy(&format!("{FAST} {}", "x".repeat(97)), &spec)
                .unwrap_err()
                .contains("96 bytes")
        );
    }
}

#[cfg(test)]
mod composition_tests {
    use super::super::{Decision, Parser};
    use crate::decision::temporal::{Action, Limits, TemporalMonitor};

    const LAW: &str = include_str!("../../../examples/canary.law.pasco");
    const RECIPE: &str = "compose Trial {
        sensor release breach failed_when true;
        streak healthy 3 to 5 failed 2;
        deadline 6 ticks;
        work <= 24;
        effects release { rollback, pause };
    }";

    fn source(recipe: &str) -> String {
        format!("{}{}", LAW.split_once("monitor Canary").unwrap().0, recipe)
    }

    #[test]
    fn composition_requires_exact_sensor_and_bounded_obligations() {
        let good = source(RECIPE);
        for (from, to) in [
            ("release breach", "owner breach"),
            ("release breach", "release unknown"),
            ("failed_when true", "failed_when 0"),
            ("3 to 5", "0 to 5"),
            ("3 to 5", "6 to 5"),
            ("failed 2", "failed 0"),
            ("3 to 5", "3 to 64"),
            ("failed 2", "failed 63"),
            ("deadline 6", "deadline 0"),
            ("deadline 6", "deadline 257"),
            ("budget 6", "budget 5"),
            ("24;", "18446744073709551616;"),
            ("24;", "24ms;"),
            ("effects release", "effects public"),
            ("rollback, pause", ""),
            ("rollback, pause", "rollback,"),
            ("rollback, pause", "hold"),
            ("rollback, pause", "advance, advance"),
            ("rollback, pause", "advance, pause, rollback, advance"),
            ("work <= 24;", "work <= 24; work <= 30;"),
        ] {
            let bad = good.replacen(from, to, 1);
            assert_ne!(bad, good);
            assert!(Decision::compile_sensor(&bad).is_err(), "accepted {bad}");
        }
        assert!(Decision::compile(&good).is_err());
        assert!(TemporalMonitor::compile(&format!("{good}{RECIPE}")).is_err());
        for token in Parser::new(RECIPE).unwrap().tokens {
            assert!(TemporalMonitor::compile(&source(&RECIPE[..token.start])).is_err());
        }
    }

    #[test]
    fn pins_bind_policy_but_ignore_comments_and_effect_order() {
        let monitor = |s: &str| TemporalMonitor::compile(&source(s)).unwrap();
        let m = monitor(RECIPE);
        let id = m.monitor_id();
        let other = monitor(&RECIPE.replace("rollback, pause", "pause, // order\nrollback"));
        assert_eq!(other.monitor_id(), id);
        let old = TemporalMonitor::compile(LAW).unwrap();
        assert_eq!(old.sensor().contract_id(), m.sensor().contract_id());
        assert_ne!(old.monitor_id(), id);
        assert_eq!(
            m.composition().unwrap().effects().collect::<Vec<_>>(),
            [Action::Rollback, Action::Pause]
        );
        for (before, after) in [
            ("3 to 5", "4 to 5"),
            ("3 to 5", "3 to 4"),
            ("failed 2", "failed 3"),
            ("true", "false"),
            ("6 ticks", "5 ticks"),
            ("24", "25"),
            ("rollback, pause", "pause"),
        ] {
            assert_ne!(monitor(&RECIPE.replace(before, after)).monitor_id(), id);
        }
        let shorthand = "strategy S { advance after 3; }";
        assert!(old.admit(shorthand, Limits::default()).is_err());
        assert!(m.admit(shorthand, Limits::default()).is_ok());
        for token in Parser::new(shorthand).unwrap().tokens {
            assert!(
                m.admit(&shorthand[..token.start], Limits::default())
                    .is_err()
            );
        }
        assert!(
            m.admit(
                "strategy S { advance after 3; deadline 7 }",
                Limits::default()
            )
            .is_err()
        );
    }

    #[test]
    fn generated_node_indices_preserve_the_strategy_protocol() {
        let recipe = RECIPE.replace("3 to 5 failed 2", "3 to 14 failed 12");
        let (_, spec) = super::super::sensor(&source(&recipe)).unwrap();
        let spec = spec.unwrap();
        assert!(
            spec.nodes
                .windows(2)
                .all(|pair| pair[0].name < pair[1].name)
        );
        assert_eq!(spec.nodes[0].name, "failed1");
        assert_eq!(spec.nodes[1].name, "failed10");
        assert_eq!(spec.nodes[usize::from(spec.initial)].name, "fresh");
    }

    #[test]
    fn shorthand_is_an_ordinary_admitted_table_even_with_one_node() {
        let single = RECIPE
            .replace("3 to 5 failed 2", "1 to 1 failed 1")
            .replace("6 ticks", "1 ticks");
        let m = TemporalMonitor::compile(&source(&single)).unwrap();
        let admit = |source| m.admit(source, Limits::default()).unwrap();
        let shorthand = admit("strategy Now { advance after 1 }");
        let table = admit(
            "strategy Direct { state fresh {
            healthy advance failed rollback inconclusive pause
        } }",
        );
        assert_eq!(shorthand.id(), table.id());
        assert_eq!(shorthand.usage().states, 1);
        assert_eq!(shorthand.usage().edges, 3);
    }
}
