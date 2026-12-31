import ValuedExchange.Core

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E]

def chartArc (V W : Valuation E) (I J : Finset E) (a b : E) : Prop :=
  (a ∈ I ∧ b ∈ J ∧ V.valid (swap I a b)) ∨
  (a ∈ J ∧ b ∈ I ∧ W.valid (swap J a b))

def chartWeight (V W : Valuation E) (I J : Finset E) (a b : E) : ℝ :=
  if a ∈ I then gain V I a b else gain W J a b

def chartAdjusted (V W : Valuation E) (I J : Finset E) (p : E → ℝ) (a b : E) : ℝ :=
  chartWeight V W I J a b + p b - p a

def chartTight (V W : Valuation E) (I J : Finset E) (p : E → ℝ) (a b : E) : Prop :=
  chartArc V W I J a b ∧ chartAdjusted V W I J p a b = 0

theorem chart_red_iff {V W : Valuation E} {I J : Finset E} (hD : Disjoint I J)
    {a b : E} (ha : a ∈ I) (hb : b ∈ J) :
    chartArc V W I J a b ↔ V.valid (swap I a b) := by
  constructor
  · rintro (h | h)
    · exact h.2.2
    · exact (Finset.disjoint_left.mp hD ha h.1).elim
  · exact fun h => Or.inl ⟨ha,hb,h⟩

theorem chart_blue_iff {V W : Valuation E} {I J : Finset E} (hD : Disjoint I J)
    {a b : E} (ha : a ∈ J) (hb : b ∈ I) :
    chartArc V W I J a b ↔ W.valid (swap J a b) := by
  constructor
  · rintro (h | h)
    · exact (Finset.disjoint_left.mp hD h.1 ha).elim
    · exact h.2.2
  · exact fun h => Or.inr ⟨ha,hb,h⟩

theorem chart_weight_red {V W : Valuation E} {I J : Finset E} {a b : E}
    (ha : a ∈ I) : chartWeight V W I J a b = gain V I a b := by
  simp [chartWeight,ha]

theorem chart_weight_blue {V W : Valuation E} {I J : Finset E}
    (hD : Disjoint I J) {a b : E} (ha : a ∈ J) :
    chartWeight V W I J a b = gain W J a b := by
  simp [chartWeight, Finset.disjoint_left.mp hD.symm ha]

theorem chart_adjusted_red {V W : Valuation E} {I J : Finset E}
    (hD : Disjoint I J) (p : E → ℝ) {a b : E} (ha : a ∈ I) (hb : b ∈ J) :
    chartAdjusted V W I J p a b = gain (V.priced p) I a b := by
  rw [chartAdjusted, chart_weight_red ha, priced_gain V p ha (Finset.disjoint_left.mp hD.symm hb)]

theorem chart_adjusted_blue {V W : Valuation E} {I J : Finset E}
    (hD : Disjoint I J) (p : E → ℝ) {a b : E} (ha : a ∈ J) (hb : b ∈ I) :
    chartAdjusted V W I J p a b = gain (W.priced p) J a b := by
  rw [chartAdjusted, chart_weight_blue hD ha, priced_gain W p ha (Finset.disjoint_left.mp hD hb)]

theorem chart_cap_of_global {V W : Valuation E} {I J : Finset E}
    (hD : Disjoint I J) (p : E → ℝ) (hI : GlobalMax (V.priced p) I)
    (hJ : GlobalMax (W.priced p) J) :
    ∀ a b, chartArc V W I J a b → chartAdjusted V W I J p a b ≤ 0 := by
  intro a b hab
  rcases hab with ⟨ha,hb,h⟩ | ⟨ha,hb,h⟩
  · rw [chart_adjusted_red hD p ha hb, gain, sub_nonpos]
    exact hI.2 _ h
  · rw [chart_adjusted_blue hD p ha hb, gain, sub_nonpos]
    exact hJ.2 _ h

theorem chart_global_of_cap [Fintype E] {V W : Valuation E} {S I J : Finset E}
    (hD : Disjoint I J) (hcover : I ∪ J = S)
    (hI : V.valid I) (hJ : W.valid J)
    (hSubV : ∀ X, V.valid X → X ⊆ S) (hSubW : ∀ X, W.valid X → X ⊆ S)
    (p : E → ℝ)
    (hcap : ∀ a b, chartArc V W I J a b → chartAdjusted V W I J p a b ≤ 0) :
    GlobalMax (V.priced p) I ∧ GlobalMax (W.priced p) J := by
  constructor
  · apply local_to_global
    refine ⟨hI,?_⟩
    intro u hu v hv hSw
    have hvS : v ∈ S := hSubV _ hSw (by simp [swap])
    have hvJ : v ∈ J := by
      rw [← hcover] at hvS
      exact (Finset.mem_union.mp hvS).resolve_left hv
    have hh := hcap u v ((chart_red_iff hD hu hvJ).mpr hSw)
    rw [chart_adjusted_red hD p hu hvJ, gain, sub_nonpos] at hh
    exact hh
  · apply local_to_global
    refine ⟨hJ,?_⟩
    intro u hu v hv hSw
    have hvS : v ∈ S := hSubW _ hSw (by simp [swap])
    have hvI : v ∈ I := by
      rw [← hcover] at hvS
      exact (Finset.mem_union.mp hvS).resolve_right hv
    have hh := hcap u v ((chart_blue_iff hD hu hvI).mpr hSw)
    rw [chart_adjusted_blue hD p hu hvI, gain, sub_nonpos] at hh
    exact hh

end ValuedExchange

#print axioms ValuedExchange.chart_cap_of_global
#print axioms ValuedExchange.chart_global_of_cap
