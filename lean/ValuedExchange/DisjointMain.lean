import ValuedExchange.Component
import ValuedExchange.BonusOpt
import ValuedExchange.PriceSplit

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E] [Fintype E]

theorem exact_one_disjoint (ω : Valuation E) {A B T F : Finset E}
    (hAB : Disjoint A B) (hA : ω.valid A) (hB : ω.valid B)
    (hT : T ⊆ A) (hF : F ⊆ B) (hCount : F.card < T.card)
    (hBound : ∀ X, ω.valid X → X ⊆ A ∪ B) :
    Goal ω A B T F := by
  classical
  by_contra hNo
  let P := Pool.initial A B T F hAB hT hF
  let V := P.redVal ω
  let W := P.blueVal ω
  have hD : Disjoint T F := Disjoint.mono hT hF hAB
  have hCover : T ∪ F = P.free := rfl
  have hTV : V.valid T := (Pool.red_valid _ _ _).mpr
    ⟨(P.free_subsets hCover).1, by simpa [P,Pool.initial_red] using hA⟩
  have hFV : W.valid F := (Pool.blue_valid _ _ _).mpr
    ⟨(P.free_subsets hCover).2, by simpa [P,Pool.initial_blue] using hB⟩
  obtain ⟨I,J,hOpt,hScore⟩ := exists_partition_opt V W P.free T F hD hCover hTV hFV
  have hIcard := V.card_eq T I hTV hOpt.2.2.1
  have hJcard := W.card_eq F J hFV hOpt.2.2.2.1
  have hCount' : J.card < I.card := by omega
  have hScore' : ω.value A + ω.value B ≤ V.value I + W.value J := by
    simpa only [V,W,Pool.red_value,Pool.blue_value, P,Pool.initial_red,Pool.initial_blue] using hScore
  obtain ⟨p,hRed,hBlue⟩ := common_prices V W P.free I J hOpt
    (fun X hX => ((Pool.red_valid _ _ _).mp hX).1)
    (fun X hX => ((Pool.blue_valid _ _ _).mp hX).1)
  have hCap := chart_cap_of_global hOpt.1 p hRed hBlue
  let R := chartTight V W I J p
  obtain ⟨z,hz,hCompCount⟩ := SCC.exists_more_red R I J hCount'
  have hSpecial : ∀ g ∈ P.blueFixed, ∃ qg : ℝ,
      ∀ a ∈ SCC.part R z I,
        (ω.valid (swap (P.red I) a g) →
          gain ω (P.red I) a g + qg - p a < 0) ∧
        (ω.valid (swap (P.blue J) g a) →
          gain ω (P.blue J) g a + p a - qg < 0) := by
    intro g hg
    let P' := P.promote g hg
    have hStrict : ∀ X Y : Finset E, Disjoint X Y →
        X ∪ Y = P'.free → (P'.redVal ω).valid X → (P'.blueVal ω).valid Y →
        g ∈ X → (P'.redVal ω).value X + (P'.blueVal ω).value Y < V.value I + W.value J := by
      intro X Y hXY hXYcover hX hY hXg
      by_contra! hge
      apply hNo
      exact goal_of_promoted_allocation P ω hAB hA rfl rfl
        (Pool.initial_total A B T F hAB hT hF) g hg hXY hXYcover hX hY hXg
        (hScore'.trans hge)
    obtain ⟨ε,hε,hBoost⟩ := promote_bonus_opt P ω hOpt g hg hStrict
    obtain ⟨pg,hRg,hBg⟩ := common_prices ((P'.redVal ω).priced (bonus g ε))
      (P'.blueVal ω) P'.free I (insert g J) hBoost
      (fun X hX => ((Pool.red_valid _ _ _).mp hX).1)
      (fun X hX => ((Pool.blue_valid _ _ _).mp hX).1)
    have hOff := offset_nonincrease P ω hOpt.1 hOpt.2.1 g hg ε p pg hRg hBg
    refine ⟨pg g - (pg z - p z) + ε/2,?_⟩
    intro a ha
    have haI := (SCC.mem_part.mp ha).1
    have haSame := (SCC.mem_part.mp ha).2
    have hd := SCC.same_eq_of_nonincrease hOff haSame
    exact special_caps_of_offset P ω hOpt.1 hOpt.2.1 g hg hε p pg
      (pg z - p z) haI hd hRg hBg
  apply component_price_finish P ω hOpt.1 hOpt.2.1 hOpt.2.2.1 hOpt.2.2.2.1 ?_
    p hCap z hCompCount hSpecial
  intro X hX
  rw [show P.total = A ∪ B from Pool.initial_total A B T F hAB hT hF]
  exact hBound X hX

end ValuedExchange

#print axioms ValuedExchange.exact_one_disjoint
