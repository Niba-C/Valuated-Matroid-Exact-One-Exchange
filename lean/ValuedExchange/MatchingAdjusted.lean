import ValuedExchange.MatchingUnique
import ValuedExchange.CycleMatching

open scoped BigOperators

namespace ValuedExchange

variable {E : Type*} [DecidableEq E]

theorem matching_adjusted_sum (ν : Valuation E) (I : Finset E)
    (p : E → ℝ) {U V : Finset E} (m : Matching U V) :
    (∑ u : ↥U, (gain ν I u.val (m u).val + p (m u).val - p u.val)) =
      matchingGain ν I m + (∑ v : ↥V, p v.val) - ∑ u : ↥U, p u.val := by
  classical
  unfold matchingGain
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [m.sum_comp (fun v : ↥V => p v.val)]

theorem uniqueMax_of_adjusted (ν : Valuation E) (I : Finset E)
    (p : E → ℝ) (μ : ℝ) {U V : Finset E} (m : Matching U V)
    (hm : matchingFeasible ν I m)
    (htight : ∀ u : ↥U,
      gain ν I u.val (m u).val + p (m u).val - p u.val = μ)
    (hcap : ∀ u : ↥U, ∀ v : ↥V, ν.valid (swap I u.val v.val) →
      gain ν I u.val v.val + p v.val - p u.val ≤ μ)
    (huniq : ∀ u : ↥U, ∀ v : ↥V, ν.valid (swap I u.val v.val) →
      gain ν I u.val v.val + p v.val - p u.val = μ → m u = v) :
    uniqueMaxMatching ν I m := by
  refine ⟨hm, ?_⟩
  intro m' hm' hne
  have hlt := Graph.unique_max_tight_matching
    (fun a b => gain ν I a b + p b - p a) μ
    (fun a b => ν.valid (swap I a b)) m htight hcap huniq m' hne hm'
  rw [matching_adjusted_sum ν I p m', matching_adjusted_sum ν I p m] at hlt
  linarith

theorem paired_gain_pos_of_tight (ν ξ : Valuation E) (I J : Finset E)
    (p : E → ℝ) (μ : ℝ) {U V : Finset E}
    (e : Matching U V) (f : Matching V U)
    (hμ : 0 < μ) (hU : U.Nonempty)
    (he : ∀ a : ↥U,
      gain ν I a.val (e a).val + p (e a).val - p a.val = μ)
    (hf : ∀ b : ↥V,
      gain ξ J b.val (f b).val + p (f b).val - p b.val = μ) :
    0 < matchingGain ν I e + matchingGain ξ J f := by
  classical
  have hse :
      (∑ a : ↥U, (gain ν I a.val (e a).val + p (e a).val - p a.val)) =
        (Fintype.card ↥U : ℝ) * μ := by
    simp_rw [he]
    simp [nsmul_eq_mul]
  have hsf :
      (∑ b : ↥V, (gain ξ J b.val (f b).val + p (f b).val - p b.val)) =
        (Fintype.card ↥V : ℝ) * μ := by
    simp_rw [hf]
    simp [nsmul_eq_mul]
  rw [matching_adjusted_sum ν I p e] at hse
  rw [matching_adjusted_sum ξ J p f] at hsf
  have hcard : 0 < (Fintype.card ↥U : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast Finset.card_pos.mpr hU
  have hpos := mul_pos hcard hμ
  have hnonneg : 0 ≤ (Fintype.card ↥V : ℝ) * μ :=
    mul_nonneg (Nat.cast_nonneg _) hμ.le
  linarith

end ValuedExchange

#print axioms ValuedExchange.uniqueMax_of_adjusted
#print axioms ValuedExchange.paired_gain_pos_of_tight
