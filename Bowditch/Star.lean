import Bowditch.Statement

/-!
# The set `W` is star-shaped about `(1/3, 1/3, 1/3)`

For `(a, b, c) ∈ W` and weights `μ, ν ≥ 0` with `μ + ν = 1`, the point
`μ • (1/3, 1/3, 1/3) + ν • (a, b, c)` lies in `W`.

The pairwise-product bound uses one observation: for `p ∈ W` all moduli are `< 1`, and then
`|a| + |b| ≤ 3/2` (otherwise both would exceed `1/2`, giving `|ab| > 1/4`).  With this,
`(μ/3 + ν|a|)(μ/3 + ν|b|) < 1/4 = (μ+ν)²/4` is a sum of nonnegative terms, one of them positive.
-/

namespace Bowditch

lemma W_re_nonneg {p : Triple} (hp : p ∈ W) : 0 ≤ p.1.re ∧ 0 ≤ p.2.1.re ∧ 0 ≤ p.2.2.re := by
  obtain ⟨hs, -, -, -, ha, hb, hc, -⟩ := hp
  have := congrArg Complex.re hs
  simp at this
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Part (iii): `|u| < 1` when `|uv|, |uw| < 1/4` and `Re v + Re w ≥ 1/2`. -/
lemma norm_lt_one_aux (u v w : ℂ) (h1 : ‖u * v‖ < 1 / 4) (h2 : ‖u * w‖ < 1 / 4)
    (hvw : 1 / 2 ≤ v.re + w.re) : ‖u‖ < 1 := by
  rw [norm_mul] at h1 h2
  have hv := Complex.re_le_norm v
  have hw := Complex.re_le_norm w
  have hu := norm_nonneg u
  by_contra hcon
  push Not at hcon
  rcases le_total (1 / 4 : ℝ) ‖v‖ with h | h
  · nlinarith
  · have : (1 / 4 : ℝ) ≤ ‖w‖ := by linarith
    nlinarith

lemma W_norm_lt_one {p : Triple} (hp : p ∈ W) : ‖p.1‖ < 1 ∧ ‖p.2.1‖ < 1 ∧ ‖p.2.2‖ < 1 := by
  obtain ⟨hs, -, -, -, ha, hb, hc, hab, hbc, hca⟩ := hp
  have hre := congrArg Complex.re hs
  simp at hre
  refine ⟨?_, ?_, ?_⟩
  · exact norm_lt_one_aux _ p.2.1 p.2.2 hab (by rwa [mul_comm] at hca) (by linarith)
  · exact norm_lt_one_aux _ p.2.2 p.1 hbc (by rwa [mul_comm] at hab) (by linarith)
  · exact norm_lt_one_aux _ p.1 p.2.1 hca (by rwa [mul_comm] at hbc) (by linarith)

/-- The real inequality behind part (iv). -/
lemma real_bound (α β μ ν : ℝ) (hα : 0 ≤ α) (hα1 : α < 1) (hβ1 : β < 1)
    (hαβ : α * β < 1 / 4) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : μ + ν = 1) :
    (μ / 3 + ν * α) * (μ / 3 + ν * β) < 1 / 4 := by
  have hsum : α + β ≤ 3 / 2 := by
    by_contra h
    push Not at h
    have h1 : 1 / 2 < α := by linarith
    have h2 : 1 / 2 < β := by linarith
    nlinarith
  have hμ' : μ = 1 - ν := by linarith
  subst hμ'
  rcases eq_or_lt_of_le hν with h0 | h0
  · subst h0; norm_num
  · have : 0 < ν ^ 2 * (1 / 4 - α * β) := by positivity
    nlinarith [mul_nonneg hμ hν, mul_nonneg (mul_nonneg hμ hν) (by linarith : (0:ℝ) ≤ 3 / 2 - (α + β)),
      mul_nonneg hμ hμ]

/-- One coordinate of the segment point. -/
lemma seg_ne_zero (u : ℂ) (hu : u ≠ 0) (hre : 0 ≤ u.re) (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hμν : μ + ν = 1) : (μ : ℂ) * (1 / 3) + (ν : ℂ) * u ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have hμ0 : μ = 0 := by nlinarith [mul_nonneg hν hre]
  have hν1 : ν = 1 := by linarith
  apply hu
  simpa [hμ0, hν1] using h

lemma seg_re_le (u : ℂ) (hre : u.re ≤ 1 / 2) (μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hμν : μ + ν = 1) : ((μ : ℂ) * (1 / 3) + (ν : ℂ) * u).re ≤ 1 / 2 := by
  simp
  nlinarith [mul_le_mul_of_nonneg_left hre hν]

lemma seg_prod (u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (huv : ‖u * v‖ < 1 / 4) (μ ν : ℝ)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : μ + ν = 1) :
    ‖((μ : ℂ) * (1 / 3) + (ν : ℂ) * u) * ((μ : ℂ) * (1 / 3) + (ν : ℂ) * v)‖ < 1 / 4 := by
  have key : ∀ w : ℂ, ‖(μ : ℂ) * (1 / 3) + (ν : ℂ) * w‖ ≤ μ / 3 + ν * ‖w‖ := by
    intro w
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real, abs_of_nonneg hμ, abs_of_nonneg hν]
    ring
  rw [norm_mul]
  rw [norm_mul] at huv
  calc _ ≤ (μ / 3 + ν * ‖u‖) * (μ / 3 + ν * ‖v‖) :=
        mul_le_mul (key u) (key v) (norm_nonneg _) (by positivity)
    _ < 1 / 4 := real_bound _ _ _ _ (norm_nonneg _) hu hv huv hμ hν hμν

theorem star : StarClaim := by
  intro p hp μ ν hμ hν hμν
  have hW := hp
  obtain ⟨hs, ha0, hb0, hc0, ha, hb, hc, hab, hbc, hca⟩ := hp
  obtain ⟨ra, rb, rc⟩ := W_re_nonneg hW
  obtain ⟨na, nb, nc⟩ := W_norm_lt_one hW
  have e1 : (μ • (((1 / 3 : ℂ), (1 / 3 : ℂ), (1 / 3 : ℂ)) : Triple) + ν • p) =
      ((μ : ℂ) * (1 / 3) + (ν : ℂ) * p.1, (μ : ℂ) * (1 / 3) + (ν : ℂ) * p.2.1,
        (μ : ℂ) * (1 / 3) + (ν : ℂ) * p.2.2) := by
    ext <;> simp [Complex.real_smul]
  rw [e1]
  refine ⟨?_, seg_ne_zero _ ha0 ra μ ν hμ hν hμν, seg_ne_zero _ hb0 rb μ ν hμ hν hμν,
    seg_ne_zero _ hc0 rc μ ν hμ hν hμν, seg_re_le _ ha μ ν hμ hν hμν,
    seg_re_le _ hb μ ν hμ hν hμν, seg_re_le _ hc μ ν hμ hν hμν,
    seg_prod _ _ na nb hab μ ν hμ hν hμν, seg_prod _ _ nb nc hbc μ ν hμ hν hμν,
    seg_prod _ _ nc na hca μ ν hμ hν hμν⟩
  have hμν' : (μ : ℂ) + (ν : ℂ) = 1 := by exact_mod_cast hμν
  linear_combination (ν : ℂ) * hs + hμν'

end Bowditch
