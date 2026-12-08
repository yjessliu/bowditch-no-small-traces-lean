import Mathlib

/-!
# Statement: the no-small-trace stratum of Bowditch's conjecture

B. H. Bowditch, *Markoff triples and quasifuchsian groups*, Proc. London Math. Soc. (3) 77 (1998),
Conjecture A: a Markoff map lies in `Φ_Q` if and only if it corresponds to a quasi-Fuchsian
representation.  Bowditch shows that the conjecture is equivalent to the connectedness of
`Φ_Q / ℤ₂²`, and (his Theorem 4) that the quasi-Fuchsian Markoff maps are exactly those in the
component of `Φ_Q / ℤ₂²` that contains the modular torus `(3,3,3)`.

This file states the combinatorial and analytic core of the result "every Markoff map with no
simple trace of modulus `≤ 2` is quasi-Fuchsian": such a map can be joined to the modular torus
(up to the sign changes `ℤ₂²` and change of generators) by a path that never leaves the stratum.
Together with Bowditch's Theorem 4 (not formalised here) this gives quasi-Fuchsianity.

## Model of Markoff maps

A Markoff map is determined by its triple of values `(x, y, z)` at one vertex of the trivalent
tree; the triple satisfies the Markoff equation `x² + y² + z² = xyz`.  Moving to an adjacent vertex
replaces one coordinate by the value of the region on the far side of the edge
(`x ↦ yz − x`, and its two analogues: the *Vieta moves*).  Since the tree is connected, the values
of the Markoff map at all complementary regions (the traces of all essential simple closed curves)
are exactly the coordinates of all triples reachable from `(x, y, z)` by Vieta moves.
-/

namespace Bowditch

/-- Triples of complex numbers: the values `(x, y, z)` of a Markoff map at one vertex. -/
abbrev Triple := ℂ × ℂ × ℂ

/-- The Markoff equation `x² + y² + z² = xyz` (type-preserving characters of the once-punctured
torus: `tr ρ([A,B]) = −2`). -/
def IsMarkoff (t : Triple) : Prop :=
  t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = t.1 * t.2.1 * t.2.2

/-- The three Vieta moves (moving to an adjacent vertex of the tree). -/
def vieta : Fin 3 → Triple → Triple
  | 0, t => (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2)   -- (x, y, z) ↦ (yz − x, y, z)
  | 1, t => (t.1, t.2.2 * t.1 - t.2.1, t.2.2)     -- (x, y, z) ↦ (x, zx − y, z)
  | 2, t => (t.1, t.2.1, t.1 * t.2.1 - t.2.2)     -- (x, y, z) ↦ (x, y, xy − z)

/-- `Reach t u`: the triple `u` is obtained from `t` by a finite sequence of Vieta moves, i.e. `u`
is the triple of the same Markoff map at another vertex of the tree. -/
inductive Reach (t : Triple) : Triple → Prop
  | refl : Reach t t
  | step {u : Triple} (i : Fin 3) : Reach t u → Reach t (vieta i u)

/-- All three coordinates have modulus greater than `2`. -/
def AllLarge (t : Triple) : Prop :=
  2 < ‖t.1‖ ∧ 2 < ‖t.2.1‖ ∧ 2 < ‖t.2.2‖

/-- **The no-small-trace stratum** (`Ω(2) = ∅`): Markoff triples all of whose simple traces (the
coordinates of all triples reachable by Vieta moves) have modulus greater than `2`.  This set is
contained in Bowditch's domain `Φ_Q` (no trace in `[-2,2]`, and no region in `Ω(2)` at all). -/
def NoSmallTraces : Set Triple :=
  {t | IsMarkoff t ∧ ∀ u, Reach t u → AllLarge u}

/-- A (weak) sink: at each of the three edges at the vertex, the arrow points towards the vertex
(ties resolved towards the vertex), i.e. the value across the edge is at least as large. -/
def IsSink (t : Triple) : Prop :=
  ‖t.1‖ ≤ ‖t.2.1 * t.2.2 - t.1‖ ∧ ‖t.2.1‖ ≤ ‖t.2.2 * t.1 - t.2.1‖ ∧
    ‖t.2.2‖ ≤ ‖t.1 * t.2.1 - t.2.2‖

/-- The modular torus `(3,3,3)` up to the Klein four-group `ℤ₂²` of sign changes of two
coordinates: `(3ε₁, 3ε₂, 3ε₃)` with `εᵢ = ±1` and `ε₁ε₂ε₃ = 1`. -/
def IsModularTorusSign (t : Triple) : Prop :=
  ∃ e₁ e₂ e₃ : ℂ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧
    e₁ * e₂ * e₃ = 1 ∧ t = (3 * e₁, 3 * e₂, 3 * e₃)

/-- A triple of the Markoff map of the modular torus, up to sign changes: obtained by Vieta moves
from some `(3ε₁, 3ε₂, 3ε₃)`. -/
def IsModularTorusClass (t : Triple) : Prop :=
  ∃ u, IsModularTorusSign u ∧ Reach u t

/-! ## The cited theorem (assumed as a hypothesis) -/

/-- **Bowditch, Corollary 3.7 (existence part), assumed.** If no simple trace has modulus `≤ 2`,
then the Markoff map has a sink: some vertex of the tree is a sink. -/
def BowditchSinkExists : Prop :=
  ∀ t ∈ NoSmallTraces, ∃ u, Reach t u ∧ IsSink u

/-! ## Bowditch's coordinates and the key lemma -/

/-- The set `W` of Bowditch coordinates `(a,b,c) = (x/yz, y/zx, z/xy)` of sinks with three large
traces: `a + b + c = 1`, `abc ≠ 0`, real parts `≤ 1/2`, pairwise products of modulus `< 1/4`. -/
def W : Set Triple :=
  {p | p.1 + p.2.1 + p.2.2 = 1 ∧ p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧
    p.1.re ≤ 1 / 2 ∧ p.2.1.re ≤ 1 / 2 ∧ p.2.2.re ≤ 1 / 2 ∧
    ‖p.1 * p.2.1‖ < 1 / 4 ∧ ‖p.2.1 * p.2.2‖ < 1 / 4 ∧ ‖p.2.2 * p.1‖ < 1 / 4}

/-- **Key lemma (star-shapedness).** `W` is star-shaped (over `ℝ`) about `(1/3, 1/3, 1/3)`. -/
def StarClaim : Prop :=
  StarConvex ℝ ((1 / 3 : ℂ), (1 / 3 : ℂ), (1 / 3 : ℂ)) W

/-- **Propagation (from Bowditch, Lemma 3.5, at the three edges of a sink).** A Markoff sink with three traces of modulus `> 2` has
no small trace at all. -/
def PropagationClaim : Prop :=
  ∀ t, IsMarkoff t → IsSink t → AllLarge t → t ∈ NoSmallTraces

/-- Non-vacuity: the modular torus `(3,3,3)` lies in the no-small-trace stratum. -/
def ModularTorusClaim : Prop :=
  ((3, 3, 3) : Triple) ∈ NoSmallTraces

/-- **Main claim, unconditional form.** A Markoff sink with three traces of modulus `> 2` is joined
to the modular torus (up to sign changes) by a path that stays in the no-small-trace stratum. -/
def SinkClaim : Prop :=
  ∀ t, IsMarkoff t → IsSink t → AllLarge t →
    ∃ e, IsModularTorusSign e ∧ JoinedIn NoSmallTraces t e

/-- **Main claim.** Assuming Bowditch's Corollary 3.7 (existence of a sink), every point of the
no-small-trace stratum is joined, by a path inside the stratum, to a triple of the modular torus
(up to sign changes and change of vertex).  With Bowditch's Section 1 (real Markoff maps in `Φ_Q`
lie in `Φ⁰_Q`) and Theorem 4 (`Φ⁰_Q` is the quasi-Fuchsian locus), neither formalised here, this
gives quasi-Fuchsianity. -/
def MainClaim : Prop :=
  BowditchSinkExists →
    ∀ t ∈ NoSmallTraces, ∃ e, IsModularTorusClass e ∧ JoinedIn NoSmallTraces t e

end Bowditch
