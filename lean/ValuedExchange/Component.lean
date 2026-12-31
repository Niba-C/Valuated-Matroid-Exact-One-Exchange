import ValuedExchange.Strict
import ValuedExchange.Terminal
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E] [Fintype E]

/-- Once strict special prices exist for one imbalanced tight component, the
maximal-overlap terminal contradiction applies. No ordinary matroid facts. -/
theorem component_price_finish (P : Pool E) (ω : Valuation E) {I J : Finset E}
    (hD : Disjoint I J) (hcover : I ∪ J = P.free)
    (hI : (P.redVal ω).valid I) (hJ : (P.blueVal ω).valid J)
    (hBound : ∀ X, ω.valid X → X ⊆ P.total)
    (p : E → ℝ)
    (hCap : ∀ a b, chartArc (P.redVal ω) (P.blueVal ω) I J a b →
      chartAdjusted (P.redVal ω) (P.blueVal ω) I J p a b ≤ 0)
    (z : E) (hCount :
      (SCC.part (chartTight (P.redVal ω) (P.blueVal ω) I J p) z J).card <
      (SCC.part (chartTight (P.redVal ω) (P.blueVal ω) I J p) z I).card)
    (hSpecial : ∀ g ∈ P.blueFixed, ∃ qg : ℝ,
      ∀ a ∈ SCC.part (chartTight (P.redVal ω) (P.blueVal ω) I J p) z I,
        (ω.valid (swap (P.red I) a g) →
          gain ω (P.red I) a g + qg - p a < 0) ∧
        (ω.valid (swap (P.blue J) g a) →
          gain ω (P.blue J) g a + p a - qg < 0)) :
    False := by
  classical
  let V := P.redVal ω
  let W := P.blueVal ω
  let A := P.red I
  let B := P.blue J
  let R := chartTight V W I J p
  let T := SCC.part R z I
  have hsub := P.free_subsets hcover
  have hfull := P.full_partition hD hcover
  have hAB : Disjoint A B := hfull.1
  have hU : A ∪ B = P.total := hfull.2
  have hAV : ω.valid A := ((Pool.red_valid _ _ _).mp hI).2
  have hBV : ω.valid B := ((Pool.blue_valid _ _ _).mp hJ).2
  have hIA : I ⊆ A := fun a ha => Finset.mem_union.mpr (Or.inl ha)
  have hJB : J ⊆ B := fun b hb => Finset.mem_union.mpr (Or.inl hb)
  have hTI : T ⊆ I := SCC.part_subset R z I
  let pB : E → ℝ := fun b =>
    if hb : b ∈ P.blueFixed then Classical.choose (hSpecial b hb) else p b
  have hpBJ {b : E} (hb : b ∈ J) : pB b = p b := by
    have hng := Finset.disjoint_left.mp P.free_blue (hsub.2 hb)
    simp [pB,hng]
  have hpBG {g : E} (hg : g ∈ P.blueFixed) :
      ∀ a ∈ T,
        (ω.valid (swap A a g) → gain ω A a g + pB g - p a < 0) ∧
        (ω.valid (swap B g a) → gain ω B g a + p a - pB g < 0) := by
    simpa only [pB,dite_eq_left hg] using Classical.choose_spec (hSpecial g hg)
  let big : E → ℝ := fun a => ∑ b ∈ B, max 0 (gain ω A a b + pB b)
  let q : E → ℝ := fun a => if a ∈ T then p a else if a ∈ A then big a else pB a
  have hqT {a : E} (ha : a ∈ T) : q a = p a := by simp [q,ha]
  have hqB {b : E} (hb : b ∈ B) : q b = pB b := by
    have hnA := Finset.disjoint_left.mp hAB.symm hb
    have hnT : b ∉ T := fun h => hnA (hIA (hTI h))
    simp [q,hnA,hnT]
  have hqJ {b : E} (hb : b ∈ J) : q b = p b := (hqB (hJB hb)).trans (hpBJ hb)
  have hredArc {a b : E} (ha : a ∈ I) (hb : b ∈ J) :
      chartArc V W I J a b ↔ ω.valid (swap A a b) := by
    rw [chart_red_iff hD ha hb]
    constructor
    · intro h
      have hh := ((Pool.red_valid _ _ _).mp h).2
      rw [P.red_swap ha hsub.1] at hh
      exact hh
    · intro h
      apply (Pool.red_valid _ _ _).mpr
      exact ⟨swap_subset hsub.1 (hsub.2 hb),by rwa [P.red_swap ha hsub.1]⟩
  have hblueArc {b a : E} (hb : b ∈ J) (ha : a ∈ I) :
      chartArc V W I J b a ↔ ω.valid (swap B b a) := by
    rw [chart_blue_iff hD hb ha]
    constructor
    · intro h
      have hh := ((Pool.blue_valid _ _ _).mp h).2
      rw [P.blue_swap hb hsub.2] at hh
      exact hh
    · intro h
      apply (Pool.blue_valid _ _ _).mpr
      exact ⟨swap_subset hsub.2 (hsub.1 ha),by rwa [P.blue_swap hb hsub.2]⟩
  have hredAdj {a b : E} (ha : a ∈ I) :
      chartAdjusted V W I J p a b = gain ω A a b + p b - p a := by
    rw [chartAdjusted,chart_weight_red ha]
    exact congrArg (fun v : ℝ => v + p b - p a) (P.red_gain ω ha hsub.1)
  have hblueAdj {b a : E} (hb : b ∈ J) :
      chartAdjusted V W I J p b a = gain ω B b a + p a - p b := by
    rw [chartAdjusted,chart_weight_blue hD hb]
    exact congrArg (fun v : ℝ => v + p a - p b) (P.blue_gain ω hb hsub.2)
  have hAmax : GlobalMax (ω.priced q) A := by
    apply local_to_global
    refine ⟨hAV,?_⟩
    intro a ha b hnb hvalid
    have hbTotal : b ∈ P.total := hBound _ hvalid (by simp [swap])
    have hb : b ∈ B := by
      rw [← hU] at hbTotal
      exact (Finset.mem_union.mp hbTotal).resolve_left hnb
    have hineq : gain ω A a b + q b - q a ≤ 0 := by
      by_cases haT : a ∈ T
      · rw [hqT haT]
        rcases Finset.mem_union.mp (show b ∈ J ∪ P.blueFixed from hb) with hbJ | hbG
        · rw [hqJ hbJ]
          have hc := hCap a b ((hredArc (hTI haT) hbJ).mpr hvalid)
          rw [hredAdj (hTI haT)] at hc
          exact hc
        · rw [hqB hb]
          exact le_of_lt ((hpBG hbG a haT).1 hvalid)
      · have he : q a = big a := by simp [q,haT,ha]
        rw [he,hqB hb]
        have hf : ∀ x ∈ B, 0 ≤ max 0 (gain ω A a x + pB x) :=
          fun x _ => le_max_left _ _
        have hh := Finset.single_le_sum hf hb
        have hh' : gain ω A a b + pB b ≤ big a :=
          (le_max_right _ _).trans hh
        linarith
    rwa [← priced_gain ω q ha hnb, gain, sub_nonpos] at hineq
  have hBCap : ∀ a ∈ T, ∀ b ∈ B, ω.valid (swap B b a) →
      gain (ω.priced q) B b a ≤ 0 := by
    intro a ha b hb hv
    have hna : a ∉ B := Finset.disjoint_left.mp hAB (hIA (hTI ha))
    rw [priced_gain ω q hb hna, hqT ha]
    rcases Finset.mem_union.mp (show b ∈ J ∪ P.blueFixed from hb) with hbJ | hbG
    · rw [hqJ hbJ]
      have hh := hCap b a ((hblueArc hbJ (hTI ha)).mpr hv)
      rw [hblueAdj hbJ] at hh
      exact hh
    · rw [hqB hb]
      exact le_of_lt ((hpBG hbG a ha).2 hv)
  have hBTight : ∀ a ∈ T, ∀ b ∈ B, ω.valid (swap B b a) →
      gain (ω.priced q) B b a = 0 → b ∈ J ∧ R b a := by
    intro a ha b hb hv he
    have hna : a ∉ B := Finset.disjoint_left.mp hAB (hIA (hTI ha))
    rw [priced_gain ω q hb hna, hqT ha] at he
    rcases Finset.mem_union.mp (show b ∈ J ∪ P.blueFixed from hb) with hbJ | hbG
    · rw [hqJ hbJ] at he
      exact ⟨hbJ, (hblueArc hbJ (hTI ha)).mpr hv,
        (hblueAdj hbJ).trans he⟩
    · rw [hqB hb] at he
      have hh := (hpBG hbG a ha).2 hv
      linarith
  have hRTight : ∀ a ∈ T, ∀ b ∈ J, ω.valid (swap A a b) →
      gain (ω.priced q) A a b = 0 → R a b := by
    intro a ha b hb hv he
    have hnb : b ∉ A := Finset.disjoint_left.mp hAB.symm (hJB hb)
    rw [priced_gain ω q (hIA (hTI ha)) hnb, hqT ha, hqJ hb] at he
    exact ⟨(hredArc (hTI ha) hb).mpr hv,(hredAdj (hTI ha)).trans he⟩
  exact maximal_component_contradiction (ω.priced q) A B I J hAB hIA hJB
    hAmax hBV R z hCount hBCap hBTight hRTight

end ValuedExchange

#print axioms ValuedExchange.component_price_finish
