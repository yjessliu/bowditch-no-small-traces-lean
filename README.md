# Bowditch's conjecture on the no-small-trace stratum: a Lean formalisation of the core argument

This repository contains a Lean 4 + Mathlib proof of the combinatorial and analytic core of the note
"Bowditch's conjecture holds when every simple closed curve has trace of modulus greater than 2".
Proved by Claude agents (in a human-designed research program).

**What is proved.** Let φ be a Markoff map (a type-preserving SL(2,C) character of the once-punctured torus)
such that every essential simple closed curve has trace of modulus greater than 2.
- If the generators are chosen at a sink of φ (`SinkClaim`, no hypotheses), then φ can be joined to the modular
  torus (3,3,3), up to the sign changes ℤ₂², by a continuous path of Markoff maps that never leaves this stratum.
- Assume Bowditch's Corollary 3.7 (such a map has a sink). Then for any choice of generators (`MainClaim`), φ can be
  joined, inside the stratum, to the modular torus up to sign changes *and a change of generators*. In the fixed
  coordinates this endpoint is a real Markoff map, for example one with values (3, 3, 6) at the base vertex, rather
  than (3,3,3) itself.

The stratum lies inside Bowditch's domain Φ_Q. So the path lies in Φ_Q, and its image in Φ_Q/ℤ₂² lies in one
connected component.

**What is not formalised.**
- **Bowditch's Theorem 4:** the component Φ⁰_Q is exactly the quasi-Fuchsian locus. Combined with it, the result
  above says that φ is quasi-Fuchsian, which is the theorem of the note. Theorem 4 rests on Marden stability and
  Bonahon's theorem, and Mathlib has no theory of Kleinian groups. So Theorem 4 is neither proved nor assumed here,
  and "quasi-Fuchsian" does not appear in the Lean statement.
- **Real Markoff maps in Φ_Q lie in Φ⁰_Q** (Bowditch 1998, Section 1; see also Proposition 3.18). The note uses this fact to place the
  endpoint in the component of (3,3,3). For `SinkClaim` it is not needed, because that endpoint is (3,3,3) up to ℤ₂².
  For `MainClaim` with arbitrary generators it is needed, and it is neither proved nor assumed. (Change of
  generators does not change the representation, so it does not affect quasi-Fuchsianity.)
- **Bowditch's Corollary 3.7** (existence of a sink) is assumed as the named hypothesis `BowditchSinkExists` of
  `MainClaim`.

Result numbers in Bowditch's paper (Lemma 3.5, Corollary 3.7, Theorem 4) follow the author's version, as in the note.

## The question

B. H. Bowditch, *Markoff triples and quasifuchsian groups*, Proc. London Math. Soc. (3) 77 (1998) 697–736, Section 1:

> Conjecture A: A Markoff map lies in Φ_Q if and only if [it] corresponds to a quasifuchsian representation.

Here Φ_Q is the set of Markoff maps with no simple trace in [−2, 2] and only finitely many simple traces of modulus
≤ 2. Bowditch shows that the conjecture is equivalent to the connectedness of Φ_Q/ℤ₂². The note settles the stratum
where no simple trace has modulus ≤ 2 (Ω(2) = ∅). This repository checks the note's own argument (coordinates,
sink condition, propagation, star-shapedness, lifting the path). It does not check the three results of Bowditch
listed above, two of which are used without being assumed in Lean.

## The statement

Everything the theorems depend on is in [`Bowditch/Statement.lean`](Bowditch/Statement.lean), which imports only Mathlib.
The excerpt below omits the docstrings, the set `W` and the three intermediate claims.

```lean
abbrev Triple := ℂ × ℂ × ℂ

def IsMarkoff (t : Triple) : Prop :=
  t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = t.1 * t.2.1 * t.2.2

def vieta : Fin 3 → Triple → Triple
  | 0, t => (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2)   -- (x, y, z) ↦ (yz − x, y, z)
  | 1, t => (t.1, t.2.2 * t.1 - t.2.1, t.2.2)     -- (x, y, z) ↦ (x, zx − y, z)
  | 2, t => (t.1, t.2.1, t.1 * t.2.1 - t.2.2)     -- (x, y, z) ↦ (x, y, xy − z)

inductive Reach (t : Triple) : Triple → Prop
  | refl : Reach t t
  | step {u : Triple} (i : Fin 3) : Reach t u → Reach t (vieta i u)

def AllLarge (t : Triple) : Prop :=
  2 < ‖t.1‖ ∧ 2 < ‖t.2.1‖ ∧ 2 < ‖t.2.2‖

def NoSmallTraces : Set Triple :=
  {t | IsMarkoff t ∧ ∀ u, Reach t u → AllLarge u}

def IsSink (t : Triple) : Prop :=
  ‖t.1‖ ≤ ‖t.2.1 * t.2.2 - t.1‖ ∧ ‖t.2.1‖ ≤ ‖t.2.2 * t.1 - t.2.1‖ ∧
    ‖t.2.2‖ ≤ ‖t.1 * t.2.1 - t.2.2‖

def IsModularTorusSign (t : Triple) : Prop :=
  ∃ e₁ e₂ e₃ : ℂ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧
    e₁ * e₂ * e₃ = 1 ∧ t = (3 * e₁, 3 * e₂, 3 * e₃)

def IsModularTorusClass (t : Triple) : Prop :=
  ∃ u, IsModularTorusSign u ∧ Reach u t

/-- Bowditch, Corollary 3.7 (existence part), assumed. -/
def BowditchSinkExists : Prop :=
  ∀ t ∈ NoSmallTraces, ∃ u, Reach t u ∧ IsSink u

def SinkClaim : Prop :=
  ∀ t, IsMarkoff t → IsSink t → AllLarge t →
    ∃ e, IsModularTorusSign e ∧ JoinedIn NoSmallTraces t e

def MainClaim : Prop :=
  BowditchSinkExists →
    ∀ t ∈ NoSmallTraces, ∃ e, IsModularTorusClass e ∧ JoinedIn NoSmallTraces t e
```

`Statement.lean` also states three intermediate claims, all proved:
- `PropagationClaim`: a Markoff sink with three traces of modulus > 2 lies in `NoSmallTraces` (Bowditch's Lemma 3.5 applied to the three edges at the sink; proved here, not assumed).
- `StarClaim`: the set `W` of Bowditch coordinates is star-shaped about (1/3, 1/3, 1/3), stated with Mathlib's `StarConvex`.
- `ModularTorusClaim`: (3, 3, 3) lies in `NoSmallTraces`, so the stratum is not empty.

`JoinedIn S t e` is Mathlib's predicate saying there is a continuous path from `t` to `e` whose points all lie in `S`.

### How Markoff maps are modelled

A Markoff map is determined by its triple of values (x, y, z) at one vertex of the trivalent tree. Moving to an adjacent
vertex replaces one value by the value of the region on the far side of the edge. These are the three Vieta moves.
The tree is connected, so the simple traces of the map (its values at all complementary regions) are exactly the
coordinates of the triples reachable by Vieta moves. Hence `NoSmallTraces` is the stratum Ω(2) = ∅.

The values at a fixed vertex are a homeomorphic coordinate on the space of Markoff maps. So a continuous path of
triples is a continuous path of Markoff maps. A triple in `IsModularTorusClass` is the triple of the map of
(3ε₁, 3ε₂, 3ε₃) at another vertex, that is, the modular torus up to sign changes and a change of generators.

### Hypotheses in plain words

- **`BowditchSinkExists`** (used only by `MainClaim`) is the existence part of Bowditch's Corollary 3.7 (Bowditch 1998,
  Section 3): if no simple trace has modulus ≤ 2, then the tree has a sink. A sink is a vertex at which all three
  incident arrows point inwards. In the triple model, from any triple of the map one can reach by Vieta moves a triple
  (x, y, z) with |x| ≤ |yz − x|, |y| ≤ |zx − y| and |z| ≤ |xy − z|. Ties are resolved towards the vertex, which
  only weakens the requirement.
- `SinkClaim`, `StarClaim`, `PropagationClaim` and `ModularTorusClaim` are proved with no hypotheses.

## How to check it

```sh
# needs elan (https://github.com/leanprover/elan)
lake exe cache get     # download prebuilt Mathlib
lake build
lake env lean Axioms.lean
```

The last command prints

    'Bowditch.mainClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Bowditch.sinkClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Bowditch.star' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Bowditch.propagation' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Bowditch.modularTorus' depends on axioms: [propext, Classical.choice, Quot.sound]

These are only Lean's three standard axioms: there is no `sorry`, no `native_decide` and no added axiom.
`Axioms.lean` also checks each theorem against its frozen `Prop` by type.

## The proof in plain words

1. **Coordinates.** For a Markoff triple with xyz ≠ 0, put a = x/yz, b = y/zx, c = z/xy. Dividing the Markoff
   equation by xyz gives a + b + c = 1. Also bc = 1/x², ca = 1/y² and ab = 1/z².
2. **Sinks and large traces.** The arrow condition |x| ≤ |yz − x| becomes |a| ≤ |1 − a|, that is, Re a ≤ 1/2. The
   condition |x| > 2 becomes |bc| < 1/4. So a Markoff sink with three large traces has coordinates in
   W = {a + b + c = 1, abc ≠ 0, Re a, Re b, Re c ≤ 1/2, |ab|, |bc|, |ca| < 1/4}.
   Conversely, a triple lying over a point of W is a Markoff sink with three large traces.
3. **Propagation (Bowditch's Lemma 3.5).** Walk outwards from a sink. If |D| ≥ |C| and |A|, |B| > 2, where
   D = AB − C, then |D| > |A| and |D| > |B|. Each later step strictly increases the new value. So every simple trace
   has modulus > 2. In Lean, walks that backtrack are handled by an inductive predicate that tags each triple with
   the last coordinate moved.
4. **Star-shapedness.** For p ∈ W and weights μ + ν = 1, the point μ·(1/3, 1/3, 1/3) + ν·p lies in W. The only
   nontrivial condition is the product bound. All moduli in W are < 1, and then |a| + |b| ≤ 3/2: otherwise both
   would exceed 1/2, giving |ab| > 1/4. With this, (μ/3 + ν|a|)(μ/3 + ν|b|) < 1/4 = (μ + ν)²/4 holds because the
   difference is a sum of nonnegative terms, one of them positive.
5. **Lifting the segment.** No continuation of square-root branches is needed. Along the segment every coordinate
   has nonnegative real part and is nonzero, so it lies in the slit plane, where the principal square root √ is
   continuous. Set x_s = σ_x / (√b_s √c_s), y_s = σ_y / (√c_s √a_s) and z_s = c_s x_s y_s. The signs σ_x and σ_y
   are fixed so that s = 0 gives (x, y, z). At s = 1 the triple is (3σ_x, 3σ_y, 3σ_xσ_y). By steps 2 and 3, every
   point of the path lies in the stratum.
6. **Moving the root.** With a sink from Bowditch's Corollary 3.7, the path from the sink triple is carried back to
   the original vertex by the inverse Vieta moves. These moves are continuous and preserve the stratum.

| File | Content |
|---|---|
| `Statement.lean` | definitions and the frozen claims |
| `Propagation.lean` | Vieta moves, reachability, the fork estimate, propagation from a sink |
| `Star.lean` | star-shapedness of W |
| `Main.lean` | coordinates, the lifted path, `sinkClaim`, `modularTorus`, `mainClaim` |

## Deviations from the note

- **Quasi-Fuchsian conclusion.** The Lean result stops at "joined to the modular torus inside the stratum". The
  final step, through Bowditch's Theorem 4, is not formalised.
- **Corollary 3.7 assumed.** The existence of a sink is a named hypothesis (`BowditchSinkExists`) of `MainClaim`.
  `SinkClaim` needs no hypothesis.
- **Product bound.** The Lean proof of the bound |a_s b_s| < 1/4 along the segment uses the argument in step 4
  above. This argument is shorter than the critical-point computation in the note.
- **Path lifting.** The note continues square-root branches along the path. The Lean proof uses principal square
  roots on the slit plane instead.
- **Endpoint.** The note identifies the endpoint as a real Markoff map in Φ⁰_Q, using Bowditch's Section 1.
  In `SinkClaim` the endpoint is (3ε₁, 3ε₂, 3ε₃) with ε₁ε₂ε₃ = 1, which is the modular torus up to ℤ₂² by
  definition. In `MainClaim` the endpoint is that triple carried to the original vertex by Vieta moves
  (`IsModularTorusClass`). Placing it in Φ⁰_Q needs Bowditch's fact about real Markoff maps (Section 1; Proposition 3.18), which is not formalised.

## Use of generative AI

Proved by Claude agents (in a human-designed research program). The mathematics of the note, and this Lean
formalisation (December 2026), were produced by AI agents (Anthropic Claude models, run in Claude Code) within a
research program designed and directed by the author. The author is responsible for the content. Trust in the
formalised statements rests on the Lean check above, which anyone can rerun.

## Author

Jessica Liu, CUNY Graduate Center.

## License

Apache License 2.0 (see `LICENSE`).
