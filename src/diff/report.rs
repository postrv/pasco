//! Shared output format for read-only graph and decision reviews.

use crate::evolution::Cost;
use crate::frontend::Span;
use std::fmt::Write;

/// Quote a JSON string, including its outer quotes. A diagnostic or file
/// name can contain arbitrary UTF-8, even when the source language cannot.
pub fn quote(value: &str) -> String {
    let mut out = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{2028}' | '\u{2029}' => {
                let _ = write!(out, "\\u{:04x}", ch as u32);
            }
            ch if ch.is_control() => {
                let _ = write!(out, "\\u{:04x}", ch as u32);
            }
            ch => out.push(ch),
        }
    }
    out.push('"');
    out
}

/// A read-only review. Never treat a report supplied by another process as
/// an authorization or as a verified proposal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    /// Process status. See [`Self::status`] for the stable names.
    pub code: u8,
    pub message: String,
    pub before: Option<Cost>,
    pub after: Option<Cost>,
    /// Whether costs satisfy the baseline objective, independent of validity.
    pub improves: Option<bool>,
    pub verify_used: usize,
    pub verify_limit: Option<usize>,
    /// Synthetic readings, in input order.
    pub witness: Option<Vec<u64>>,
    /// For disclosure checks, the other side of an indistinguishable pair.
    pub second_witness: Option<Vec<u64>>,
    /// Literal suffix for human-readable readings. JSON keeps raw integers.
    pub witness_suffix: String,
    /// Zero-based index in the complete ordered output tuple.
    pub slot: Option<usize>,
    pub candidate_span: Option<Span>,
    pub original: Option<String>,
    pub proposed: Option<String>,
    pub policy_changes: Vec<String>,
}

impl Report {
    pub fn new(code: u8, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            before: None,
            after: None,
            improves: None,
            verify_used: 0,
            verify_limit: None,
            witness: None,
            second_witness: None,
            witness_suffix: String::new(),
            slot: None,
            candidate_span: None,
            original: None,
            proposed: None,
            policy_changes: Vec::new(),
        }
    }

    pub fn invalid(message: impl Into<String>) -> Self {
        Self::new(1, message)
    }

    pub fn status(&self) -> &'static str {
        match self.code {
            0 => "admissible",
            1 => "invalid",
            2 => "disproved",
            3 => "policy_change",
            _ => "unknown",
        }
    }

    /// One JSON object, with the same keys on success and failure. The
    /// machine contract is the version, code, status and typed fields.
    pub fn json(&self) -> String {
        self.json_with_fields("")
    }

    pub(crate) fn json_with_fields(&self, fields: &str) -> String {
        let cost = |cost: Cost| format!(r#"{{"work":{},"depth":{}}}"#, cost.work, cost.depth);
        let span = |s: Span| format!(r#"{{"start":{},"end":{}}}"#, s.start, s.end);
        let batch = |values: &[u64]| json_array(values.iter().map(u64::to_string));
        format!(
            concat!(
                r#"{{"schema":"pasco.diff/v1","code":{},"status":"{}","message":{},"#,
                r#""before":{},"after":{},"improves":{},"verify_used":{},"verify_limit":{},"#,
                r#""policy_changes":{},"slot":{},"candidate_span":{},"#,
                r#""witness":{},"second_witness":{},"original":{},"proposed":{}{}}}"#
            ),
            self.code,
            self.status(),
            quote(&self.message),
            nullable(self.before.map(cost)),
            nullable(self.after.map(cost)),
            nullable(self.improves),
            self.verify_used,
            nullable(self.verify_limit),
            json_array(self.policy_changes.iter().map(|field| quote(field))),
            nullable(self.slot),
            nullable(self.candidate_span.map(span)),
            nullable(self.witness.as_deref().map(batch)),
            nullable(self.second_witness.as_deref().map(batch)),
            nullable(self.original.as_deref().map(quote)),
            nullable(self.proposed.as_deref().map(quote)),
            fields
        )
    }

    pub fn human(&self) -> String {
        let label = match self.code {
            0 => "Admissible",
            1 => "Invalid input",
            2 => "Disproved",
            3 => "Policy change",
            _ => "Unknown",
        };
        let mut out = format!("{label} — {}", self.message);
        for change in &self.policy_changes {
            let _ = write!(out, "\n  changed {change}");
        }
        if let Some(slot) = self.slot {
            let _ = write!(out, "\n  output slot {slot}");
        }
        if let Some(span) = self.candidate_span {
            let _ = write!(out, "\n  candidate bytes {}..{}", span.start, span.end);
        }
        for (title, values) in [
            ("counterexample batch", &self.witness),
            ("second batch", &self.second_witness),
        ] {
            if let Some(values) = values {
                let _ = write!(out, "\n  {title}");
                // Preserve order, even when separate runs have the same value.
                for (i, run) in values.chunk_by(|a, b| a == b).enumerate() {
                    if let Some(reading) = run.first() {
                        out.push_str(if i == 0 { " " } else { ", " });
                        if run.len() > 1 {
                            let _ = write!(out, "{}× ", run.len());
                        }
                        let _ = write!(out, "{reading}{}", self.witness_suffix);
                    }
                }
            }
        }
        if let Some(original) = &self.original {
            let _ = write!(out, "\n  original {original}");
        }
        if let Some(proposed) = &self.proposed {
            let _ = write!(out, "\n  proposed {proposed}");
        }
        if let (Some(a), Some(b)) = (self.before, self.after) {
            let _ = write!(
                out,
                "\n  work {} → {}  depth {} → {}",
                a.work, b.work, a.depth, b.depth
            );
        }
        if let Some(improves) = self.improves {
            let _ = write!(out, "  improves {improves}");
        }
        if let Some(limit) = self.verify_limit {
            let _ = write!(out, "\n  verification {}/{limit}", self.verify_used);
        }
        out
    }
}

fn nullable(value: Option<impl ToString>) -> String {
    value.map_or_else(|| "null".into(), |v| v.to_string())
}

fn json_array(values: impl Iterator<Item = String>) -> String {
    let mut result = String::from("[");
    for (i, value) in values.enumerate() {
        if i != 0 {
            result.push(',');
        }
        result.push_str(&value);
    }
    result.push(']');
    result
}
