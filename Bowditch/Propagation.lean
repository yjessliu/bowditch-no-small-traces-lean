import Bowditch.Statement

/-!
# Propagation from a sink (Bowditch, Lemma 3.5)

A Markoff sink whose three traces have modulus `> 2` has every simple trace of modulus `> 2`.

We walk outwards from the sink `r`.  A triple reached by a *reduced* walk whose last move changed
coordinate `n` has all coordinates of modulus `> 2` and coordinate `n` the largest
(`Outward u n`).  Walks that backtrack are handled by the inductive predicate `Tagged`.
-/

namespace Bowditch

/-- Coordinate `i` of a triple. -/
def coord : Fin 3 → Triple → ℂ
  | 0, t => t.1
  | 1, t => t.2.1
  | 2, t => t.2.2

lemma vieta_vieta (i : Fin 3) (u : Triple) : vieta i (vieta i u) = u := by
  fin_cases i <;> simp [vieta]

lemma vieta_continuous (i : Fin 3) : Continuous (vieta i) := by
  fin_cases i
  · show Continuous fun t : Triple => (t.2.1 * t.2.2 - t.1, t.2.1, t.2.2)
    fun_prop
  · show Continuous fun t : Triple => (t.1, t.2.2 * t.1 - t.2.1, t.2.2)
    fun_prop
  · show Continuous fun t : Triple => (t.1, t.2.1, t.1 * t.2.1 - t.2.2)
    fun_prop

lemma vieta_markoff (i : Fin 3) (u : Triple) (h : IsMarkoff u) : IsMarkoff (vieta i u) := by
  obtain ⟨x, y, z⟩ := u
  unfold IsMarkoff at *
  fin_cases i <;> simp [vieta] <;> linear_combination h

lemma Reach.trans {a b c : Triple} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  induction h2 with
  | refl => exact h1
  | step i _ ih => exact Reach.step i ih

lemma Reach.symm {a b : Triple} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact Reach.refl
  | @step u i _ ih =>
    have : Reach (vieta i u) u := by
      have := Reach.step (t := vieta i u) i Reach.refl
      rwa [vieta_vieta] at this
    exact this.trans ih

lemma Reach.markoff {a b : Triple} (h : Reach a b) (ha : IsMarkoff a) : IsMarkoff b := by
  induction h with
  | refl => exact ha
  | step i _ ih => exact vieta_markoff i _ ih

/-! ## Two norm estimates -/

/-- The fork estimate: if `|w| ≤ |pq − w|` and `|p|, |q| > 2` then `|pq − w| > |p|, |q|`. -/
lemma fork (p q w : ℂ) (hp : 2 < ‖p‖) (hq : 2 < ‖q‖) (hw : ‖w‖ ≤ ‖p * q - w‖) :
    ‖p‖ < ‖p * q - w‖ ∧ ‖q‖ < ‖p * q - w‖ := by
  have h1 : ‖p * q‖ ≤ ‖p * q - w‖ + ‖w‖ := by
    have := norm_add_le (p * q - w) w
    simpa using this
  rw [norm_mul] at h1
  constructor <;> nlinarith

/-- Growth: if `|w| ≤ max(|a|, |b|)` and `|a|, |b| > 2` then `|w| ≤ |ab − w|`. -/
lemma grow (a b w : ℂ) (ha : 2 < ‖a‖) (hb : 2 < ‖b‖) (hw : ‖w‖ ≤ ‖a‖ ∨ ‖w‖ ≤ ‖b‖) :
    ‖w‖ ≤ ‖a * b - w‖ := by
  have h1 : ‖a * b‖ ≤ ‖a * b - w‖ + ‖w‖ := by
    have := norm_add_le (a * b - w) w
    simpa using this
  rw [norm_mul] at h1
  rcases hw with hw | hw <;> nlinarith

/-! ## Walking outwards -/

/-- All coordinates large, and coordinate `n` is the largest. -/
def Outward (u : Triple) (n : Fin 3) : Prop :=
  AllLarge u ∧ ∀ k, ‖coord k u‖ ≤ ‖coord n u‖

lemma outward_step (u : Triple) (j : Fin 3) (hu : AllLarge u)
    (hj : ‖coord j u‖ ≤ ‖coord j (vieta j u)‖) : Outward (vieta j u) j := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨hx, hy, hz⟩ := hu
  fin_cases j <;> simp [coord, vieta] at hj ⊢
  · obtain ⟨h1, h2⟩ := fork y z x hy hz hj
    refine ⟨⟨by linarith, hy, hz⟩, ?_⟩
    intro k; fin_cases k <;> simp [coord] <;> linarith
  · obtain ⟨h1, h2⟩ := fork z x y hz hx hj
    refine ⟨⟨hx, by linarith, hz⟩, ?_⟩
    intro k; fin_cases k <;> simp [coord] <;> linarith
  · obtain ⟨h1, h2⟩ := fork x y z hx hy hj
    refine ⟨⟨hx, hy, by linarith⟩, ?_⟩
    intro k; fin_cases k <;> simp [coord] <;> linarith

lemma outward_grow (u : Triple) (n j : Fin 3) (hu : Outward u n) (hjn : j ≠ n) :
    ‖coord j u‖ ≤ ‖coord j (vieta j u)‖ := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨⟨hx, hy, hz⟩, hmax⟩ := hu
  have h0 := hmax 0
  have h1 := hmax 1
  have h2 := hmax 2
  fin_cases j <;> fin_cases n <;> simp [coord, vieta] at hjn h0 h1 h2 ⊢
  · exact grow y z x hy hz (Or.inl h0)
  · exact grow y z x hy hz (Or.inr h0)
  · exact grow z x y hz hx (Or.inr h1)
  · exact grow z x y hz hx (Or.inl h1)
  · exact grow x y z hx hy (Or.inl h2)
  · exact grow x y z hx hy (Or.inr h2)

/-- Reduced walks from the root `r`, tagged with the last coordinate moved. -/
inductive Tagged (r : Triple) : Triple → Option (Fin 3) → Prop
  | root : Tagged r r none
  | step {u : Triple} {o : Option (Fin 3)} (j : Fin 3) :
      Tagged r u o → o ≠ some j → Tagged r (vieta j u) (some j)

lemma Tagged.back {r u : Triple} {n : Fin 3} (h : Tagged r u (some n)) :
    ∃ o, Tagged r (vieta n u) o := by
  cases h with
  | step j h' _ => exact ⟨_, by rwa [vieta_vieta]⟩

lemma tagged_of_reach {r u : Triple} (h : Reach r u) : ∃ o, Tagged r u o := by
  induction h with
  | refl => exact ⟨none, Tagged.root⟩
  | @step u i _ ih =>
    obtain ⟨o, ho⟩ := ih
    by_cases hoi : o = some i
    · subst hoi; exact ho.back
    · exact ⟨_, Tagged.step i ho hoi⟩

lemma tagged_outward {r : Triple} (hs : IsSink r) (hl : AllLarge r) {u : Triple}
    {o : Option (Fin 3)} (h : Tagged r u o) :
    (o = none → u = r) ∧ ∀ n, o = some n → Outward u n := by
  induction h with
  | root => exact ⟨fun _ => rfl, fun n hn => (by simp at hn)⟩
  | @step u o j h hoj ih =>
    refine ⟨fun hn => (by simp at hn), ?_⟩
    rintro n hn
    cases hn
    cases o with
    | none =>
      have hu : u = r := ih.1 rfl
      subst hu
      apply outward_step _ _ hl
      obtain ⟨x, y, z⟩ := u
      obtain ⟨h0, h1, h2⟩ := hs
      fin_cases j <;> simpa [coord, vieta] using by assumption
    | some m =>
      have hm : Outward u m := ih.2 m rfl
      have hjm : j ≠ m := fun e => hoj (by rw [e])
      exact outward_step _ _ hm.1 (outward_grow u m j hm hjm)

theorem propagation : PropagationClaim := by
  intro t ht hs hl
  refine ⟨ht, fun u hu => ?_⟩
  obtain ⟨o, ho⟩ := tagged_of_reach hu
  obtain ⟨h1, h2⟩ := tagged_outward hs hl ho
  cases o with
  | none => rw [h1 rfl]; exact hl
  | some n => exact (h2 n rfl).1

end Bowditch
