import ValuedExchange.Core
open scoped BigOperators
namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E]

def Goal (ω : Valuation E) (A B T F : Finset E) : Prop :=
  ∃ U V : Finset E,
    U ⊆ T ∧ V ⊆ B \ A ∧ U.card = V.card ∧
    (V ∩ ((B \ A) \ F)).card = 1 ∧
    ω.valid (transfer A U V) ∧ ω.valid (transfer B V U) ∧
    ω.value A + ω.value B ≤ ω.value (transfer A U V) + ω.value (transfer B V U)

theorem transfer_from_partition {A B P Q : Finset E}
    (hAB : Disjoint A B) (hPQ : Disjoint P Q) (hUnion : P ∪ Q = A ∪ B) :
    transfer A (A \ P) (P ∩ B) = P ∧
    transfer B (P ∩ B) (A \ P) = Q := by
  classical
  have hcover (z : E) : z ∈ P ∨ z ∈ Q ↔ z ∈ A ∨ z ∈ B := by
    simpa only [Finset.mem_union] using (show z ∈ P ∪ Q ↔ z ∈ A ∪ B by rw [hUnion])
  constructor
  · ext z
    simp only [transfer, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨ha, hn⟩ | ⟨hp, _⟩)
      · by_contra hnp
        exact hn ⟨ha, hnp⟩
      · exact hp
    · intro hp
      rcases (hcover z).mp (Or.inl hp) with ha | hb
      · exact Or.inl ⟨ha, fun h => h.2 hp⟩
      · exact Or.inr ⟨hp, hb⟩
  · ext z
    simp only [transfer, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨hb, hn⟩ | ⟨ha, hnp⟩)
      · rcases (hcover z).mpr (Or.inr hb) with hp | hq
        · exact False.elim (hn ⟨hp, hb⟩)
        · exact hq
      · rcases (hcover z).mpr (Or.inl ha) with hp | hq
        · exact False.elim (hnp hp)
        · exact hq
    · intro hq
      have hnp : z ∉ P := fun hp => Finset.disjoint_left.mp hPQ hp hq
      rcases (hcover z).mp (Or.inr hq) with ha | hb
      · exact Or.inr ⟨ha, hnp⟩
      · exact Or.inl ⟨hb, fun h => hnp h.1⟩

theorem exchange_card_from_partition {A B P Q : Finset E}
    (hAB : Disjoint A B) (hPQ : Disjoint P Q) (hUnion : P ∪ Q = A ∪ B)
    (hc : A.card = P.card) :
    (A \ P).card = (P ∩ B).card := by
  classical
  have hPA : (P ∩ A) ∪ (P ∩ B) = P := by
    ext z
    constructor
    · simp only [Finset.mem_union, Finset.mem_inter]
      rintro (h | h) <;> exact h.1
    · intro hp
      have h : z ∈ A ∪ B := by rw [← hUnion]; exact Finset.mem_union.mpr (Or.inl hp)
      rcases Finset.mem_union.mp h with ha | hb
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hp, ha⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hp, hb⟩))
  have hD : Disjoint (P ∩ A) (P ∩ B) := by
    exact Finset.disjoint_left.mpr (fun z hz hz' =>
      Finset.disjoint_left.mp hAB (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz').2)
  have hh := Finset.card_union_of_disjoint hD
  rw [hPA] at hh
  rw [Finset.card_sdiff]
  omega

theorem goal_of_partition {ω : Valuation E} {A B T F P Q : Finset E}
    (hAB : Disjoint A B) (hPQ : Disjoint P Q) (hUnion : P ∪ Q = A ∪ B)
    (hA : ω.valid A) (hP : ω.valid P) (hQ : ω.valid Q)
    (hFix : A \ T ⊆ P) (hOne : (P ∩ (B \ F)).card = 1)
    (hValue : ω.value A + ω.value B ≤ ω.value P + ω.value Q) :
    Goal ω A B T F := by
  classical
  obtain ⟨htrA, htrB⟩ := transfer_from_partition hAB hPQ hUnion
  refine ⟨A \ P, P ∩ B, ?_, ?_, exchange_card_from_partition hAB hPQ hUnion
    (ω.card_eq A P hA hP), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    by_contra h
    exact hx'.2 (hFix (Finset.mem_sdiff.mpr ⟨hx'.1, h⟩))
  · intro x hx
    have hx' := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx'.2, fun ha => Finset.disjoint_left.mp hAB ha hx'.2⟩
  · have he : (P ∩ B) ∩ ((B \ A) \ F) = P ∩ (B \ F) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp, hb⟩, ⟨⟨_, _⟩, hf⟩⟩
        exact ⟨hp, hb, hf⟩
      · rintro ⟨hp, hb, hf⟩
        exact ⟨⟨hp, hb⟩, ⟨⟨hb, fun ha => Finset.disjoint_left.mp hAB ha hb⟩, hf⟩⟩
    rwa [he]
  · rwa [htrA]
  · rwa [htrB]
  · rwa [htrA, htrB]

end ValuedExchange

#print axioms ValuedExchange.goal_of_partition
