import ValuedExchange.Core
import ValuedExchange.SCC

namespace ValuedExchange
universe u
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem maximal_component_contradiction (V : Valuation E) (A B I J : Finset E)
    (hAB : Disjoint A B) (hIA : I ⊆ A) (hJB : J ⊆ B)
    (hMax : GlobalMax V A) (hB : V.valid B)
    (R : E → E → Prop) (z : E)
    (hCount : (SCC.part R z J).card < (SCC.part R z I).card)
    (hBlueCap : ∀ x ∈ SCC.part R z I, ∀ b ∈ B,
      V.valid (swap B b x) → gain V B b x ≤ 0)
    (hBlueTight : ∀ x ∈ SCC.part R z I, ∀ b ∈ B,
      V.valid (swap B b x) → gain V B b x = 0 → b ∈ J ∧ R b x)
    (hRedTight : ∀ a ∈ SCC.part R z I, ∀ b ∈ J,
      V.valid (swap A a b) → gain V A a b = 0 → R a b) :
    False := by
  classical
  let T := SCC.part R z I
  let F := SCC.part R z J
  have hTA : T ⊆ A := (SCC.part_subset R z I).trans hIA
  have hFB : F ⊆ B := (SCC.part_subset R z J).trans hJB
  let pred : Finset E → Prop := fun X =>
    V.valid X ∧ V.value X = V.value A ∧ A \ T ⊆ X ∧ X ⊆ A ∪ F
  have hA : pred A := ⟨hMax.1,rfl,Finset.sdiff_subset,
    fun a ha => Finset.mem_union.mpr (Or.inl ha)⟩
  obtain ⟨A0,hA0,hbest⟩ := exists_best pred (fun X => (X ∩ F).card) ⟨A,hA⟩
  rcases hA0 with ⟨hA0v,hA0eq,hFix,hSub⟩
  have hA0max : GlobalMax V A0 := ⟨hA0v,fun X hX => by rw [hA0eq]; exact hMax.2 X hX⟩
  have hExists : ∃ x ∈ A0, x ∈ T := by
    by_contra hn
    have hsub : A0 ⊆ (A \ T) ∪ F := by
      intro x hx
      rcases Finset.mem_union.mp (hSub hx) with ha | hf
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,fun ht => hn ⟨x,hx,ht⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr hf)
    have hc := Finset.card_le_card hsub
    have hcu : ((A \ T) ∪ F).card ≤ (A \ T).card + F.card := Finset.card_union_le _ _
    have hcard := Finset.card_sdiff_add_card_eq_card hTA
    have hA0c := V.card_eq A0 A hA0v hMax.1
    change F.card < T.card at hCount
    omega
  obtain ⟨x,hxA0,hxT⟩ := hExists
  have hxA : x ∈ A := hTA hxT
  have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
  obtain ⟨b,hb,hA1,hB1,hgain⟩ := V.exchange A0 B hA0v hB x
    (Finset.mem_sdiff.mpr ⟨hxA0,hxB⟩)
  have hbB := (Finset.mem_sdiff.mp hb).1
  have hbA0 := (Finset.mem_sdiff.mp hb).2
  have hc1 := hA0max.2 _ hA1
  have hc2 := hBlueCap x hxT b hbB hB1
  unfold gain at hc2
  have hA1eq : V.value (swap A0 x b) = V.value A := by linarith
  have hB1eq : gain V B b x = 0 := by unfold gain; linarith
  have hbJr := hBlueTight x hxT b hbB hB1 hB1eq
  have hA1fix : A \ T ⊆ swap A0 x b := by
    intro a ha
    have ha' := Finset.mem_sdiff.mp ha
    have hne : a ≠ x := fun he => ha'.2 (he ▸ hxT)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne,hFix ha⟩))
  by_cases hbF : b ∈ F
  · have hA1sub : swap A0 x b ⊆ A ∪ F :=
      swap_subset hSub (Finset.mem_union.mpr (Or.inr hbF))
    have hCandidate : pred (swap A0 x b) := ⟨hA1,hA1eq,hA1fix,hA1sub⟩
    have hh := hbest (swap A0 x b) hCandidate
    have hxF : x ∉ F := fun h => hxB (hFB h)
    have he : swap A0 x b ∩ F = insert b (A0 ∩ F) := by
      ext y
      by_cases hy : y = b
      · subst y
        simp [swap,hbF]
      · simp only [swap, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, hy, false_or]
        constructor
        · rintro ⟨⟨_,ha⟩,hf⟩
          exact ⟨ha,hf⟩
        · rintro ⟨ha,hf⟩
          exact ⟨⟨fun he => hxF (he ▸ hf),ha⟩,hf⟩
    change (swap A0 x b ∩ F).card ≤ (A0 ∩ F).card at hh
    rw [he,Finset.card_insert_of_notMem (by simp [hbA0])] at hh
    omega
  · have hbA : b ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hbB
    let A1 := swap A0 x b
    have hA1max : GlobalMax V A1 := ⟨hA1,fun X hX => by
      change V.value X ≤ V.value (swap A0 x b)
      rw [hA1eq]
      exact hMax.2 X hX⟩
    have hbA1 : b ∈ A1 := by simp [A1,swap]
    obtain ⟨a,ha,hP,hQ,hg⟩ := V.exchange A1 A hA1 hMax.1 b
      (Finset.mem_sdiff.mpr ⟨hbA1,hbA⟩)
    have haA := (Finset.mem_sdiff.mp ha).1
    have haNA1 := (Finset.mem_sdiff.mp ha).2
    have haT : a ∈ T := by
      by_contra hn
      exact haNA1 (hA1fix (Finset.mem_sdiff.mpr ⟨haA,hn⟩))
    have hp1 := hA1max.2 _ hP
    have hp2 := hMax.2 _ hQ
    have hEq : gain V A a b = 0 := by
      unfold gain
      linarith
    have hab := hRedTight a haT b hbJr.1 hQ hEq
    have hza := (SCC.mem_part.mp haT).2
    have hzx := (SCC.mem_part.mp hxT).2
    have hzb : SCC.same R z b :=
      ⟨hza.1.trans (Relation.ReflTransGen.single hab),
       (Relation.ReflTransGen.single hbJr.2).trans hzx.2⟩
    exact hbF (SCC.mem_part.mpr ⟨hbJr.1,hzb⟩)

end ValuedExchange

#print axioms ValuedExchange.maximal_component_contradiction
