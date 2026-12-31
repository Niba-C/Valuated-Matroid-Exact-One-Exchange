import ValuedExchange.Chart
import ValuedExchange.MaxMean
import ValuedExchange.MatchingAdjusted

namespace ValuedExchange

variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem transfer_pair_partition {I J U V : Finset E}
    (hD : Disjoint I J) (hU : U ⊆ I) (hV : V ⊆ J) :
    Disjoint (transfer I U V) (transfer J V U) ∧
      transfer I U V ∪ transfer J V U = I ∪ J := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro z hz h'z
    simp only [transfer, Finset.mem_union, Finset.mem_sdiff] at hz h'z
    rcases hz with h | h <;> rcases h'z with h' | h'
    · exact Finset.disjoint_left.mp hD h.1 h'.1
    · exact h.2 h'
    · exact h'.2 h
    · exact Finset.disjoint_left.mp hD (hU h') (hV h)
  · ext z
    simp only [transfer, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h.1
      · exact Or.inr (hV h)
      · exact Or.inr h.1
      · exact Or.inl (hU h)
    · rintro (h | h)
      · by_cases hu : z ∈ U
        · exact Or.inr (Or.inr hu)
        · exact Or.inl (Or.inl ⟨h, hu⟩)
      · by_cases hv : z ∈ V
        · exact Or.inl (Or.inr hv)
        · exact Or.inr (Or.inl ⟨h, hv⟩)

/-- Elementary valued price splitting at an optimal complementary partition.
The proof uses only the actual strong valued exchange axiom and finite graphs. -/
theorem common_prices (ν ξ : Valuation E) (S I J : Finset E)
    (hOpt : PartitionOpt ν ξ S I J)
    (hSubV : ∀ X, ν.valid X → X ⊆ S)
    (hSubW : ∀ X, ξ.valid X → X ⊆ S) :
    ∃ p : E → ℝ, GlobalMax (ν.priced p) I ∧ GlobalMax (ξ.priced p) J := by
  classical
  obtain ⟨hD, hUnion, hI, hJ, hBest⟩ := hOpt
  have hnonpos : ∀ x L, Graph.SimpleCycle (chartArc ν ξ I J) x L →
      Graph.walkWeight (chartWeight ν ξ I J) x L ≤ 0 := by
    intro x L hC
    by_contra! hpos
    obtain ⟨μ, p, x', L', hμ, hcap, htight, hshort⟩ :=
      Graph.exists_shortest_maxMean (chartArc ν ξ I J) (chartWeight ν ξ I J)
        ⟨x, L, hC, hpos⟩
    let R : E → E → Prop := fun a b =>
      chartArc ν ξ I J a b ∧ chartWeight ν ξ I J a b + p b - p a = μ
    have hbi : ∀ a b, R a b → (a ∈ I ∧ b ∈ J) ∨ (a ∈ J ∧ b ∈ I) := by
      intro a b hab
      rcases hab.1 with h | h
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr ⟨h.1, h.2.1⟩
    obtain ⟨e, f, hne, heR, hfR, heU, hfU⟩ :=
      Graph.cycle_matchings (R := R) htight hshort I J hD hbi
    let U := L'.toFinset ∩ I
    let V := L'.toFinset ∩ J
    have hU : U ⊆ I := Finset.inter_subset_right
    have hV : V ⊆ J := Finset.inter_subset_right
    have hem : matchingFeasible ν I e := by
      intro a
      exact (chart_red_iff hD (hU a.prop) (hV (e a).prop)).mp (heR a).1
    have hfm : matchingFeasible ξ J f := by
      intro b
      exact (chart_blue_iff hD (hV b.prop) (hU (f b).prop)).mp (hfR b).1
    have heT : ∀ a : ↥U,
        gain ν I a.val (e a).val + p (e a).val - p a.val = μ := by
      intro a
      have hh := (heR a).2
      rw [chart_weight_red (hU a.prop)] at hh
      exact hh
    have hfT : ∀ b : ↥V,
        gain ξ J b.val (f b).val + p (f b).val - p b.val = μ := by
      intro b
      have hh := (hfR b).2
      rw [chart_weight_blue hD (hV b.prop)] at hh
      exact hh
    have heCap : ∀ a : ↥U, ∀ b : ↥V, ν.valid (swap I a.val b.val) →
        gain ν I a.val b.val + p b.val - p a.val ≤ μ := by
      intro a b hab
      have hh := hcap a.val b.val ((chart_red_iff hD (hU a.prop) (hV b.prop)).mpr hab)
      rwa [chart_weight_red (hU a.prop)] at hh
    have hfCap : ∀ b : ↥V, ∀ a : ↥U, ξ.valid (swap J b.val a.val) →
        gain ξ J b.val a.val + p a.val - p b.val ≤ μ := by
      intro b a hba
      have hh := hcap b.val a.val ((chart_blue_iff hD (hV b.prop) (hU a.prop)).mpr hba)
      rwa [chart_weight_blue hD (hV b.prop)] at hh
    have heUniq : ∀ a : ↥U, ∀ b : ↥V, ν.valid (swap I a.val b.val) →
        gain ν I a.val b.val + p b.val - p a.val = μ → e a = b := by
      intro a b hab hEq
      apply heU a b
      refine ⟨(chart_red_iff hD (hU a.prop) (hV b.prop)).mpr hab, ?_⟩
      rw [chart_weight_red (hU a.prop)]
      exact hEq
    have hfUniq : ∀ b : ↥V, ∀ a : ↥U, ξ.valid (swap J b.val a.val) →
        gain ξ J b.val a.val + p a.val - p b.val = μ → f b = a := by
      intro b a hba hEq
      apply hfU b a
      refine ⟨(chart_blue_iff hD (hV b.prop) (hU a.prop)).mpr hba, ?_⟩
      rw [chart_weight_blue hD (hV b.prop)]
      exact hEq
    have heMax := uniqueMax_of_adjusted ν I p μ e hem heT heCap heUniq
    have hfMax := uniqueMax_of_adjusted ξ J p μ f hfm hfT hfCap hfUniq
    obtain ⟨hI', hgainI⟩ :=
      unique_max_matching_exchange ν I U V hI hU (Disjoint.mono_right hV hD) e heMax
    obtain ⟨hJ', hgainJ⟩ :=
      unique_max_matching_exchange ξ J V U hJ hV (Disjoint.mono_right hU hD.symm) f hfMax
    obtain ⟨hD', hUnion'⟩ := transfer_pair_partition hD hU hV
    have hbound := hBest (transfer I U V) (transfer J V U) hD'
      (hUnion'.trans hUnion) hI' hJ'
    have hgain := paired_gain_pos_of_tight ν ξ I J p μ e f hμ hne heT hfT
    linarith
  obtain ⟨p, hcap⟩ := Graph.potential_of_noPositive
    (chartArc ν ξ I J) (chartWeight ν ξ I J) hnonpos
  exact ⟨p, chart_global_of_cap hD hUnion hI hJ hSubV hSubW p hcap⟩

end ValuedExchange

#print axioms ValuedExchange.common_prices
