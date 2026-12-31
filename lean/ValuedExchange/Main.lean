
import ValuedExchange.DisjointMain

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E] [Fintype E]

theorem lift_transfer_common {A B U V : Finset E} (hU : U ⊆ A \ B) :
    transfer (A \ B) U V ∪ (A ∩ B) = transfer A U V := by
  classical
  ext x
  simp only [transfer, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  by_cases h : x ∈ U
  · have hnB := (Finset.mem_sdiff.mp (hU h)).2
    simp [h,hnB]
  · simp [h]
    tauto

/-- Arbitrary finite-ground valued matroid, arbitrary finite initial bases,
no initial optimality, prescribed target subset and protected donor subset.
The two transfers are finite and their total value does not decrease. -/
theorem exact_one_exchange (ω : Valuation E) {A B T F : Finset E}
    (hA : ω.valid A) (hB : ω.valid B)
    (hT : T ⊆ A \ B) (hF : F ⊆ B \ A)
    (hcount : F.card < T.card) :
    ∃ U V : Finset E,
      U ⊆ T ∧ V ⊆ B \ A ∧ U.card = V.card ∧
      (V ∩ ((B \ A) \ F)).card = 1 ∧
      ω.valid (transfer A U V) ∧ ω.valid (transfer B V U) ∧
      ω.value A + ω.value B ≤
        ω.value (transfer A U V) + ω.value (transfer B V U) := by
  classical
  let A' := A \ B
  let B' := B \ A
  let C := A ∩ B
  let S := A' ∪ B'
  have hD : Disjoint A' B' := by
    exact Finset.disjoint_left.mpr (by
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have hSC : Disjoint S C := by
    exact Finset.disjoint_left.mpr (by
      intro x hx hc
      have hc' := Finset.mem_inter.mp hc
      rcases Finset.mem_union.mp hx with ha | hb
      · exact (Finset.mem_sdiff.mp ha).2 hc'.2
      · exact (Finset.mem_sdiff.mp hb).2 hc'.1)
  let ν := ω.cond S C hSC
  have hAeq : A' ∪ C = A := Finset.sdiff_union_inter A B
  have hBeq : B' ∪ C = B := by
    change (B \ A) ∪ (A ∩ B) = B
    rw [Finset.inter_comm, Finset.sdiff_union_inter]
  have hA' : ν.valid A' := ⟨fun x hx => Finset.mem_union.mpr (Or.inl hx), by rwa [hAeq]⟩
  have hB' : ν.valid B' := ⟨fun x hx => Finset.mem_union.mpr (Or.inr hx), by rwa [hBeq]⟩
  have hBound : ∀ X, ν.valid X → X ⊆ A' ∪ B' := fun X hX =>
    ((cond_valid _ _ _ _ _).mp hX).1
  obtain ⟨U,V,hUT,hVB,hCard,hOne,hUA,hUB,hGain⟩ :=
    exact_one_disjoint ν hD hA' hB' hT hF hcount hBound
  have hU : U ⊆ A \ B := hUT.trans hT
  have hV : V ⊆ B \ A := hVB.trans Finset.sdiff_subset
  have hLiftA : transfer A' U V ∪ C = transfer A U V := lift_transfer_common hU
  have hLiftB : transfer B' V U ∪ C = transfer B V U := by
    change transfer (B \ A) V U ∪ (A ∩ B) = _
    rw [Finset.inter_comm]
    exact lift_transfer_common hV
  refine ⟨U,V,hUT,hV,hCard,?_,?_,?_,?_⟩
  · have he : B' \ A' = B' := by
      ext x
      simp only [Finset.mem_sdiff]
      exact ⟨And.left, fun h => ⟨h,Finset.disjoint_left.mp hD.symm h⟩⟩
    change (V ∩ ((B' \ A') \ F)).card = 1 at hOne
    rwa [he] at hOne
  · have hh := (cond_valid _ _ _ _ _).mp hUA
    rw [hLiftA] at hh
    exact hh.2
  · have hh := (cond_valid _ _ _ _ _).mp hUB
    rw [hLiftB] at hh
    exact hh.2
  · change ω.value (A' ∪ C) + ω.value (B' ∪ C) ≤
      ω.value (transfer A' U V ∪ C) + ω.value (transfer B' V U ∪ C) at hGain
    rwa [hAeq,hBeq,hLiftA,hLiftB] at hGain

end ValuedExchange

#print axioms ValuedExchange.lift_transfer_common
#print axioms ValuedExchange.exact_one_exchange
