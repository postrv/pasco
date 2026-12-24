# What does a winning ear tag promise?

The current experiment asks whether a farm can replace the code that selects
a sheep while preserving what the caller can learn and which animal it will
act on. Run `cargo run --example tags` or read the [tests](tests/tags.rs).

## The result

Four public tags, in order, are 10, 20, 30 and 40. The two batches weigh
`[55, 41, 41, 60]` and `[60, 41, 41, 55]` kg. Tags 20 and 30 tie for the
minimum in both. Only the heavier sheep change.

| Selector | Batch A | Batch B | Always a minimum? | Independent of other weights? | Always lowest tied tag? |
| --- | ---: | ---: | --- | --- | --- |
| Scan `01 02 03` | 20 | 20 | Yes | Yes | Yes |
| Tournament `02 13 01` | 30 | 30 | Yes | Yes | No |
| Choose between them with `03` | 20 | 30 | Yes | No | No |

The last three columns are universal checks for this language. The first
two are examples. In particular, replacing the scan with the tournament
preserves independence but changes which animal goes through the gate.

## Four contracts

Let `M(x)` be the set of tags attaining the minimum weight in batch `x`.
All selectors move whole records, so a result always comes from the input.
The [checker](src/tags.rs) establishes that its weight is minimal before
applying any additional rule.

| Client asks for | Rust result | Additional promise |
| --- | --- | --- |
| `MinWeight` | `u16` | Only the minimum weight is returned. |
| `MinSheepAny` | `Tag` | Any member of `M(x)` may win. |
| `MinSheepIndependent` | `Tag` | For fixed tags, equal minimum sets give equal winners across runs. |
| `MinSheepCanonical` | `Tag` | The lowest tag in `M(x)` wins. |

For a fixed selector `p`, the relational law is

```text
M(x) = M(y)  ⇒  winner(p, x) = winner(p, y)
```

This deliberately permits the winner to depend on *which sheep are tied*.
It forbids any additional dependence on the weight values, even a change to
the minimum weight itself while the same identities remain tied. The checker
uses the set internally. The caller receives one tag. A caller authorised to
learn only a weight must use the weight projection.

This is a small instance of the [refinement paradox](https://cgi.cse.unsw.edu.au/~carrollm/probs/Papers/Morgan-06.pdf).
Choosing among permitted answers can reveal information. Rejecting the
choice may require comparing two runs, an example of a
[hyperproperty](https://www.cs.cornell.edu/info/people/fbs/publications/HyperpropertiesCSFW.pdf).

## Why add one choice?

The original `Plan` can only compare two weights and swap whole records
when the left is strictly heavier. Imagine replacing every nonminimum record
with the same marker. A minimum always beats a marker, tied minima stay put,
and a comparison between two markers leaves two markers. By induction, a
fixed network's winning minimum depends only on the initial positions of
the minima. Two networks can still favour different tied sheep.

The new `Selector` accepts a single network or a bounded choice such as

```text
03 ? 01 02 03 : 02 13 01
```

The host rejects duplicate tags and orders the four records by increasing
tag. Both networks run on the same original batch and propose the record on
wire zero. The selector takes the first result if original wire 0 weighs less
than wire 3, and the second otherwise. No parity test, arithmetic, nested
choices or arbitrary Rust callbacks are available to the guest.

## Why the verifier changes

**Sixteen binary cases are insufficient.** On binary inputs to
`03 ? 01 : 01 02 03`, the first network is selected only when wire 0 is
already minimal. On `[1, 1, 0, 2]` it misses wire 2. Also, binary inputs
cannot vary the ordering of two heavier sheep while keeping the same set of
minima.

**Seventy-five orderings suffice.** Replace the smallest distinct weight
with 0, the next with 1, and so on. This preserves every strict comparison
and tie, including the choice between networks. Since records only move,
the selected input position and minimum set are preserved too. Public tag
order is fixed by the host, and the guest cannot inspect numeric tags.
The checker enumerates all length-four rank vectors without gaps, starting
at rank zero. There are 75, including all ties. Weight arithmetic or a new
way to inspect tags would require revisiting this proof.

The checker groups these runs by the 15 possible nonempty minimum sets.
Comparing each winner to one representative of its group suffices by
transitivity. A failure returns two synthetic rank witnesses, independent
of any real farm records.

**Fifteen checks suffice for an upgrade** once both programs have passed
`MinSheepIndependent`. Each has one answer per set. The method
`check_replacement` compares those answers on one input per set. Its type
excludes programs checked only for `MinSheepAny`. An application can keep its
current tie policy this way, or require the canonical policy from the start.

## Trust boundary and open decisions

- The parser, interpreter, tag normalization, rank reduction, contract
  definitions, fuel accounting and Rust host are trusted. Programs are
  bounded data. The original `Plan` grammar and 16-case verifier stay
  separate from `Selector` and its 75-case verifier.
- A choice pays one comparison plus the costs of both arms, up front.
  Refusal leaves the balance unchanged. Tag normalization is host work.
  Fixed comparison counts do not promise constant wall-clock time.
- Agreement concerns returned tags when both runs succeed. It does not
  guarantee equal resource cost, admission under a particular budget or
  permission to publish. The tagged example has no noticeboard access.
  It inspects proposals and does not install them automatically.
- The original farm example still has an opaque private finding and a
  host-controlled board. An owner read capability and guest requests for
  effects are separate design work. Before adding early exits, decide
  whether remaining fuel and refusal are observable. Before changing the
  search objective, revisit the optimality claim that depends on enumerating
  by increasing comparison count.
