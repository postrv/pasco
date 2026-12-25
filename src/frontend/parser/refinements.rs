//! A local theory can only project its single argument. Expand earlier
//! declarations to a bounded chain and check the declared ceiling even for
//! unused declarations. All ordinary graph checks still run at each use.
use super::*;
use crate::graph::InfoClass;

impl Parser<'_> {
    pub(super) fn theory(&mut self) -> Parsed<()> {
        let name = self.name()?;
        if self.theories.contains_key(&name.value)
            || matches!(
                name.value.as_str(),
                "Extrema"
                    | "OrderStatistic"
                    | "TopK"
                    | "Sorted"
                    | "CountAtLeast"
                    | "SumClamped"
                    | "Identity"
                    | "Min"
                    | "Max"
                    | "Diff"
                    | "Not"
                    | "SpreadFlag"
                    | "WithinRange"
                    | "Bucket"
                    | "Band"
                    | "Pair"
                    | "First"
                    | "Second"
                    | "MinSheepCanonical"
                    | "MinSheepIndependent"
            )
        {
            return Err(Diagnostic::new(name.span, "theory name is already defined"));
        }
        self.require("(")?;
        let parameter = self.name()?;
        if parameter.value == "batch" {
            return Err(Diagnostic::new(parameter.span, "cannot shadow batch"));
        }
        self.require(")")?;
        self.require("from")?;
        let input = self.observation()?;
        self.require("observe")?;
        let ceiling = self.observation()?;
        self.require("=")?;
        let expr = self.expr(0)?;
        let mut steps = Vec::new();
        let result = derive(&expr, &parameter.value, input.value, &mut steps)?;
        if !InfoClass::of(result).is_within(InfoClass::of(ceiling.value)) {
            return Err(Diagnostic::new(
                expr.span,
                format!("derived {result:?} exceeds theory disclosure"),
            )
            .related(ceiling.span, "declared theory ceiling"));
        }
        self.theories.insert(name.value, (input.value, steps));
        Ok(())
    }
}

fn derive(
    expr: &Expr,
    param: &str,
    input: Observation,
    steps: &mut Vec<Projection>,
) -> Parsed<Observation> {
    let (arg, expected, tail) = match &expr.value {
        ExprKind::Name(id) if id == param => return Ok(input),
        ExprKind::Project(op, arg) => (arg, None, std::slice::from_ref(op)),
        ExprKind::Refine(expected, ops, arg) => (arg, Some(*expected), ops.as_slice()),
        _ => {
            return Err(Diagnostic::new(
                expr.span,
                "a theory may only project its parameter",
            ));
        }
    };
    let mut obs = derive(arg, param, input, steps)?;
    if expected.is_some_and(|expected| expected != obs) {
        return Err(Diagnostic::new(expr.span, "theory input does not match"));
    }
    if steps.len() + tail.len() > MAX_DEPTH {
        return Err(Diagnostic::new(
            expr.span,
            "expanded theory exceeds 32 steps",
        ));
    }
    for &op in tail {
        obs = op
            .output(obs)
            .ok_or_else(|| Diagnostic::new(expr.span, "invalid theory projection"))?;
        steps.push(op);
    }
    Ok(obs)
}
