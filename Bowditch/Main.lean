import Bowditch.Propagation
import Bowditch.Star

/-!
# The main theorem

1. Bowditch's coordinates `(a, b, c) = (x/yz, y/zx, z/xy)` of a Markoff sink with three large
   traces lie in `W` (`toW`); conversely a triple over a point of `W` is a Markoff sink with three
   large traces (`fromW`).
2. Lifting the straight segment from `(a, b, c)` to `(1/3, 1/3, 1/3)`: no branch continuation is
   needed, because along the segment every coordinate has nonnegative real part and is nonzero,
   so it lies in the slit plane where the principal square root is continuous.
3. Propagation (Bowditch, Lemma 3.5) puts the lifted path in the no-small-trace stratum.
4. With Bowditch's Corollary 3.7 (a sink exists), move from any vertex to the sink by Vieta moves,
   which are continuous and preserve the stratum.
-/

open Complex

namespace Bowditch

/-- Bowditch's coordinates `(x/yz, y/zx, z/xy)`. -/
noncomputable def coords (t : Triple) : Triple :=
  (t.1 / (t.2.1 * t.2.2), t.2.1 / (t.2.2 * t.1), t.2.2 / (t.1 * t.2.1))

lemma re_le_half_of_norm_le (a : ℂ) (h : ‖a‖ ≤ ‖1 - a‖) : a.re ≤ 1 / 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
  simp at h2
  nlinarith

lemma norm_le_of_re_le_half (a : ℂ) (h : a.re ≤ 1 / 2) : ‖a‖ ≤ ‖1 - a‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply]
  nlinarith

lemma ne_zero_of_large {x : ℂ} (h : 2 < ‖x‖) : x ≠ 0 := by
  rintro rfl; simp at h; linarith

lemma inv_sq_small {z : ℂ} (h : 2 < ‖z‖) : ‖1 / z ^ 2‖ < 1 / 4 := by
  rw [norm_div, norm_one, norm_pow]
  have : (4 : ℝ) < ‖z‖ ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem toW (t : Triple) (ht : IsMarkoff t) (hs : IsSink t) (hl : AllLarge t) :
    coords t ∈ W := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ := hl
  obtain ⟨s1, s2, s3⟩ := hs
  simp only at hx hy hz s1 s2 s3
  have x0 := ne_zero_of_large hx
  have y0 := ne_zero_of_large hy
  have z0 := ne_zero_of_large hz
  unfold IsMarkoff at ht
  simp only at ht
  simp only [coords, W, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [x0, y0, z0], by simp [x0, y0, z0], by simp [x0, y0, z0], ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have e : x / (y * z) + y / (z * x) + z / (x * y) = (x ^ 2 + y ^ 2 + z ^ 2) / (x * y * z) := by
      field_simp
    rw [e, ht, div_self (by simp [x0, y0, z0])]
  · apply re_le_half_of_norm_le
    have e : 1 - x / (y * z) = (y * z - x) / (y * z) := by field_simp
    rw [e, norm_div, norm_div]
    gcongr
  · apply re_le_half_of_norm_le
    have e : 1 - y / (z * x) = (z * x - y) / (z * x) := by field_simp
    rw [e, norm_div, norm_div]
    gcongr
  · apply re_le_half_of_norm_le
    have e : 1 - z / (x * y) = (x * y - z) / (x * y) := by field_simp
    rw [e, norm_div, norm_div]
    gcongr
  · have e : x / (y * z) * (y / (z * x)) = 1 / z ^ 2 := by field_simp
    rw [e]; exact inv_sq_small hz
  · have e : y / (z * x) * (z / (x * y)) = 1 / x ^ 2 := by field_simp
    rw [e]; exact inv_sq_small hx
  · have e : z / (x * y) * (x / (y * z)) = 1 / y ^ 2 := by field_simp
    rw [e]; exact inv_sq_small hy

lemma large_of_sq (X w : ℂ) (h : X ^ 2 * w = 1) (hw : ‖w‖ < 1 / 4) : 2 < ‖X‖ := by
  have h' := congrArg norm h
  rw [norm_mul, norm_pow, norm_one] at h'
  have hX := norm_nonneg X
  by_contra hcon
  have h4 : ‖X‖ ^ 2 ≤ 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg w)]

lemma sink_of (a X V : ℂ) (ha : a ≠ 0) (hre : a.re ≤ 1 / 2) (e : a * (V - X) = X * (1 - a)) :
    ‖X‖ ≤ ‖V - X‖ := by
  have h := congrArg norm e
  rw [norm_mul, norm_mul] at h
  have h1 := norm_le_of_re_le_half a hre
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have : ‖a‖ * ‖X‖ ≤ ‖a‖ * ‖V - X‖ := by
    rw [h]; nlinarith [norm_nonneg X]
  exact le_of_mul_le_mul_left this ha'

theorem fromW (p : Triple) (hp : p ∈ W) (X Y Z : ℂ) (hX : X ^ 2 * (p.2.1 * p.2.2) = 1)
    (hY : Y ^ 2 * (p.2.2 * p.1) = 1) (hZ : Z = p.2.2 * X * Y) :
    IsMarkoff (X, Y, Z) ∧ IsSink (X, Y, Z) ∧ AllLarge (X, Y, Z) := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨hs, ha0, hb0, hc0, ha, hb, hc, hab, hbc, hca⟩ := hp
  simp only at *
  subst hZ
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold IsMarkoff
    simp only
    linear_combination (c * X ^ 2 * Y ^ 2) * hs - X ^ 2 * hY - Y ^ 2 * hX
  · exact sink_of a X _ ha0 ha (by linear_combination X * hY)
  · simp only
    exact sink_of b Y _ hb0 hb (by linear_combination Y * hX)
  · simp only
    exact sink_of c (c * X * Y) _ hc0 hc (by ring)
  · exact large_of_sq X _ hX hbc
  · exact large_of_sq Y _ hY hca
  · simp only
    exact large_of_sq (c * X * Y) (a * b)
      (by linear_combination (Y ^ 2 * c * a) * hX + hY) hab

/-! ## The lifted segment -/

/-- Principal square root. -/
noncomputable def R (w : ℂ) : ℂ := w ^ (2⁻¹ : ℂ)

lemma R_sq (w : ℂ) : R w ^ 2 = w := by
  simp [R]

lemma R_ne_zero {w : ℂ} (hw : w ≠ 0) : R w ≠ 0 := by
  intro h; apply hw; rw [← R_sq w, h]; ring

lemma slit_of (w : ℂ) (hw : w ≠ 0) (hre : 0 ≤ w.re) : w ∈ slitPlane := by
  show 0 < w.re ∨ w.im ≠ 0
  rcases eq_or_lt_of_le hre with h | h
  · right; intro him; apply hw; exact Complex.ext h.symm him
  · left; exact h

/-- The point `e = (1/3, 1/3, 1/3)`. -/
noncomputable def e3 : Triple := ((1 / 3 : ℂ), (1 / 3 : ℂ), (1 / 3 : ℂ))

/-- The segment from `p` (at `s = 0`) to `e3` (at `s = 1`). -/
noncomputable def seg (p : Triple) (s : ℝ) : Triple := s • e3 + (1 - s) • p

lemma seg_mem {p : Triple} (hp : p ∈ W) (s : unitInterval) : seg p s ∈ W :=
  star hp s.2.1 (by linarith [s.2.2]) (by ring)

lemma seg_continuous (p : Triple) : Continuous (seg p) := by
  unfold seg; fun_prop

lemma W_slit {q : Triple} (hq : q ∈ W) :
    q.1 ∈ slitPlane ∧ q.2.1 ∈ slitPlane ∧ q.2.2 ∈ slitPlane := by
  obtain ⟨r1, r2, r3⟩ := W_re_nonneg hq
  exact ⟨slit_of _ hq.2.1 r1, slit_of _ hq.2.2.1 r2, slit_of _ hq.2.2.2.1 r3⟩

/-- The lift of the segment, given the two signs `σx, σy`. -/
noncomputable def lift (p : Triple) (σx σy : ℂ) (s : unitInterval) : Triple :=
  let q := seg p s
  let X := σx / (R q.2.1 * R q.2.2)
  let Y := σy / (R q.2.2 * R q.1)
  (X, Y, q.2.2 * X * Y)

lemma lift_continuous {p : Triple} (hp : p ∈ W) (σx σy : ℂ) : Continuous (lift p σx σy) := by
  have hq : Continuous fun s : unitInterval => seg p s :=
    (seg_continuous p).comp continuous_subtypeVal
  have h1 : Continuous fun s : unitInterval => (seg p s).1 := continuous_fst.comp hq
  have h2 : Continuous fun s : unitInterval => (seg p s).2.1 :=
    continuous_fst.comp (continuous_snd.comp hq)
  have h3 : Continuous fun s : unitInterval => (seg p s).2.2 :=
    continuous_snd.comp (continuous_snd.comp hq)
  have r1 : Continuous fun s : unitInterval => R (seg p s).1 :=
    h1.cpow continuous_const (fun s => (W_slit (seg_mem hp s)).1)
  have r2 : Continuous fun s : unitInterval => R (seg p s).2.1 :=
    h2.cpow continuous_const (fun s => (W_slit (seg_mem hp s)).2.1)
  have r3 : Continuous fun s : unitInterval => R (seg p s).2.2 :=
    h3.cpow continuous_const (fun s => (W_slit (seg_mem hp s)).2.2)
  have hX : Continuous fun s : unitInterval => σx / (R (seg p s).2.1 * R (seg p s).2.2) :=
    by
      simp only [div_eq_mul_inv]
      exact continuous_const.mul ((r2.mul r3).inv₀ (fun s => mul_ne_zero
        (R_ne_zero (seg_mem hp s).2.2.1) (R_ne_zero (seg_mem hp s).2.2.2.1)))
  have hY : Continuous fun s : unitInterval => σy / (R (seg p s).2.2 * R (seg p s).1) :=
    by
      simp only [div_eq_mul_inv]
      exact continuous_const.mul ((r3.mul r1).inv₀ (fun s => mul_ne_zero
        (R_ne_zero (seg_mem hp s).2.2.2.1) (R_ne_zero (seg_mem hp s).2.1)))
  unfold lift
  exact hX.prodMk (hY.prodMk ((h3.mul hX).mul hY))

lemma lift_good {p : Triple} (hp : p ∈ W) (σx σy : ℂ) (hσx : σx ^ 2 = 1) (hσy : σy ^ 2 = 1)
    (s : unitInterval) : lift p σx σy s ∈ NoSmallTraces := by
  have hq := seg_mem hp s
  have b0 := hq.2.2.1
  have c0 := hq.2.2.2.1
  have a0 := hq.2.1
  have hXq : (σx / (R (seg p s).2.1 * R (seg p s).2.2)) ^ 2 * ((seg p s).2.1 * (seg p s).2.2)
      = 1 := by
    rw [div_pow, mul_pow, R_sq, R_sq, hσx]
    field_simp
  have hYq : (σy / (R (seg p s).2.2 * R (seg p s).1)) ^ 2 * ((seg p s).2.2 * (seg p s).1)
      = 1 := by
    rw [div_pow, mul_pow, R_sq, R_sq, hσy]
    field_simp
  have key := fromW (seg p s) hq _ _ _ hXq hYq rfl
  have hlift : lift p σx σy s = (σx / (R (seg p s).2.1 * R (seg p s).2.2),
      σy / (R (seg p s).2.2 * R (seg p s).1),
      (seg p s).2.2 * (σx / (R (seg p s).2.1 * R (seg p s).2.2)) *
        (σy / (R (seg p s).2.2 * R (seg p s).1))) := rfl
  rw [hlift]
  exact propagation _ key.1 key.2.1 key.2.2

lemma seg_zero (p : Triple) : seg p 0 = p := by simp [seg]

lemma seg_one (p : Triple) : seg p 1 = e3 := by simp [seg]

theorem sinkClaim : SinkClaim := by
  intro t ht hs hl
  have hp := toW t ht hs hl
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ := hl
  simp only at hx hy hz
  have x0 := ne_zero_of_large hx
  have y0 := ne_zero_of_large hy
  have z0 := ne_zero_of_large hz
  set p := coords (x, y, z) with hpdef
  have pa : p.1 = x / (y * z) := rfl
  have pb : p.2.1 = y / (z * x) := rfl
  have pc : p.2.2 = z / (x * y) := rfl
  have a0 := hp.2.1
  have b0 := hp.2.2.1
  have c0 := hp.2.2.2.1
  set σx := x * (R p.2.1 * R p.2.2) with hσxdef
  set σy := y * (R p.2.2 * R p.1) with hσydef
  have hσx : σx ^ 2 = 1 := by
    rw [hσxdef, mul_pow, mul_pow, R_sq, R_sq, pb, pc]; field_simp
  have hσy : σy ^ 2 = 1 := by
    rw [hσydef, mul_pow, mul_pow, R_sq, R_sq, pc, pa]; field_simp
  have Rb := R_ne_zero b0
  have Rc := R_ne_zero c0
  have Ra := R_ne_zero a0
  -- the endpoint
  have r3 : R (1 / 3) * R (1 / 3) = 1 / 3 := by rw [← sq, R_sq]
  have hend : lift p σx σy 1 = (3 * σx, 3 * σy, 3 * (σx * σy)) := by
    simp only [lift, Set.Icc.coe_one, seg_one, e3, r3]
    ext <;> simp only <;> ring
  have hstart : lift p σx σy 0 = (x, y, z) := by
    simp only [lift, Set.Icc.coe_zero, seg_zero]
    have ex : σx / (R p.2.1 * R p.2.2) = x := by rw [hσxdef]; field_simp
    have ey : σy / (R p.2.2 * R p.1) = y := by rw [hσydef]; field_simp
    ext
    · exact ex
    · exact ey
    · simp only; rw [ex, ey, pc]; field_simp
  refine ⟨(3 * σx, 3 * σy, 3 * (σx * σy)), ?_, ?_⟩
  · have hx1 : σx * σx = 1 := by rw [← sq]; exact hσx
    have hy1 : σy * σy = 1 := by rw [← sq]; exact hσy
    rcases mul_self_eq_one_iff.mp hx1 with h1 | h1 <;>
      rcases mul_self_eq_one_iff.mp hy1 with h2 | h2 <;>
      exact ⟨σx, σy, σx * σy, by simp [h1], by simp [h2], by simp [h1, h2],
        by rw [h1, h2]; ring, rfl⟩
  · refine ⟨{ toFun := lift p σx σy
              continuous_toFun := lift_continuous hp σx σy
              source' := hstart
              target' := hend }, fun s => lift_good hp σx σy hσx hσy s⟩

theorem modularTorus : ModularTorusClaim := by
  apply propagation
  · unfold IsMarkoff; norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Moving the root to the sink -/

lemma reach_map {u t : Triple} (h : Reach u t) :
    ∃ F : Triple → Triple, Continuous F ∧ F u = t ∧ ∀ v, Reach v (F v) := by
  induction h with
  | refl => exact ⟨id, continuous_id, rfl, fun v => Reach.refl⟩
  | @step w i _ ih =>
    obtain ⟨F, hF, hFu, hFr⟩ := ih
    exact ⟨vieta i ∘ F, (vieta_continuous i).comp hF, by simp [hFu],
      fun v => Reach.step i (hFr v)⟩

theorem mainClaim : MainClaim := by
  intro hB t ht
  obtain ⟨u, htu, hsink⟩ := hB t ht
  have hu : u ∈ NoSmallTraces :=
    ⟨htu.markoff ht.1, fun w hw => ht.2 w (htu.trans hw)⟩
  obtain ⟨e, he, hj⟩ := sinkClaim u hu.1 hsink (hu.2 u Reach.refl)
  obtain ⟨F, hF, hFu, hFr⟩ := reach_map htu.symm
  have hmap := hj.map (f := F) hF.continuousOn
  rw [hFu] at hmap
  refine ⟨F e, ⟨e, he, hFr e⟩, hmap.mono ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨(hFr v).markoff hv.1, fun w hw => hv.2 w ((hFr v).trans hw)⟩

end Bowditch
