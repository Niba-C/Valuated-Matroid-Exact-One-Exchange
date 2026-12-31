import ValuedExchange.MatchingDefs
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace ValuedExchange
noncomputable section
variable {E : Type*} [DecidableEq E]

theorem matchingGain_eq_sum (ν : Valuation E) (I : Finset E) {U V : Finset E}
    (m : Matching U V) : matchingGain ν I m =
    ∑ a ∈ U, if h : a ∈ U then gain ν I a (m ⟨a,h⟩).val else 0 := by
  classical
  let f : E → ℝ := fun a => if h : a ∈ U then gain ν I a (m ⟨a,h⟩).val else 0
  change (∑ a ∈ U.attach, gain ν I a.val (m a).val) = ∑ a ∈ U, f a
  rw [← Finset.sum_attach U f]
  apply Finset.sum_congr rfl
  intro a _
  simp [f, a.property]

theorem matchingGain_append (ν : Valuation E) (I : Finset E)
    {U V : Finset E} {u v : E} (hu : u ∈ U) (hv : v ∈ V)
    (m : Matching (U.erase u) (V.erase v)) :
    matchingGain ν I (appendMatching hu hv m) =
      matchingGain ν I m + gain ν I u v := by
  classical
  let f : E → ℝ := fun a =>
    if h : a ∈ U then gain ν I a (appendMatching hu hv m ⟨a,h⟩).val else 0
  let g : E → ℝ := fun a =>
    if h : a ∈ U.erase u then gain ν I a (m ⟨a,h⟩).val else 0
  simp only [matchingGain_eq_sum]
  change (∑ a ∈ U, f a) = (∑ a ∈ U.erase u, g a) + gain ν I u v
  have hpart : (∑ a ∈ U.erase u, f a) = ∑ a ∈ U.erase u, g a := by
    apply Finset.sum_congr rfl
    intro a ha
    have haU := (Finset.mem_erase.mp ha).2
    have he : (⟨a,haU⟩ : ↥U) = liftErase (⟨a,ha⟩ : ↥(U.erase u)) :=
      Subtype.ext rfl
    simp only [f, g, dite_eq_left haU, dite_eq_left ha]
    rw [he, appendMatching_other]
  rw [← Finset.sum_erase_add U f hu, hpart]
  simp [f,hu]

theorem matchingGain_remove (ν : Valuation E) (I : Finset E)
    {U V : Finset E} (m : Matching U V) (u : ↥U) :
    matchingGain ν I m = matchingGain ν I (removeMatching m u) +
      gain ν I u.val (m u).val := by
  calc
    matchingGain ν I m =
        matchingGain ν I (appendMatching u.property (m u).property (removeMatching m u)) :=
      congrArg (matchingGain ν I) (append_remove m u).symm
    _ = _ := matchingGain_append ν I _ _ _

theorem appendMatching_injective {U V : Finset E} {u v : E}
    (hu : u ∈ U) (hv : v ∈ V) :
    Function.Injective (appendMatching hu hv :
      Matching (U.erase u) (V.erase v) → Matching U V) := by
  intro m₁ m₂ h
  apply Equiv.ext
  intro z
  apply Subtype.ext
  rw [← appendMatching_other hu hv m₁ z, h, appendMatching_other hu hv m₂ z]

def uniqueMaxMatching (ν : Valuation E) (I : Finset E) {U V : Finset E}
    (m : Matching U V) : Prop :=
  matchingFeasible ν I m ∧
  ∀ m' : Matching U V, matchingFeasible ν I m' → m' ≠ m →
    matchingGain ν I m' < matchingGain ν I m

theorem uniqueMaxMatching_remove (ν : Valuation E) (I : Finset E)
    {U V : Finset E} (m : Matching U V) (u : ↥U)
    (hm : uniqueMaxMatching ν I m) :
    uniqueMaxMatching ν I (removeMatching m u) := by
  refine ⟨matchingFeasible_remove ν I m hm.1 u, ?_⟩
  intro m' hm' hne
  let e := appendMatching u.property (m u).property m'
  have heFeas : matchingFeasible ν I e :=
    matchingFeasible_append ν I _ _ m' hm' (hm.1 u)
  have heNe : e ≠ m := by
    intro h
    apply hne
    apply appendMatching_injective u.property (m u).property
    exact h.trans (append_remove m u).symm
  have hh := hm.2 e heFeas heNe
  change matchingGain ν I (appendMatching u.property (m u).property m') <
    matchingGain ν I m at hh
  rw [matchingGain_append, matchingGain_remove ν I m u] at hh
  exact (add_lt_add_iff_right _).mp hh

end
end ValuedExchange

#print axioms ValuedExchange.matchingGain_append
#print axioms ValuedExchange.matchingGain_remove
#print axioms ValuedExchange.uniqueMaxMatching_remove
