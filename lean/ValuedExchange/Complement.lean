
import ValuedExchange.Main
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E] [Fintype E]

/-- Complementary exchange removes the initial optimality premise of
Oki--Schwarcz v1, Proposition 5.10. -/
theorem exact_one_complement (ω : Valuation E) {S T X Y : Finset E}
    (hS : ω.valid S) (hT : ω.valid T) (hD : Disjoint S T)
    (hX : X ⊆ S) (hY : Y ⊆ T) (hcount : Y.card < X.card) :
    ∃ U V : Finset E,
      U ⊆ S ∧ V ⊆ T ∧ U.card = V.card ∧ (X \ U).card = 1 ∧ Y ⊆ V ∧
      ω.valid (transfer S U V) ∧ ω.valid (transfer T V U) ∧
      ω.value S + ω.value T ≤ ω.value (transfer S U V) + ω.value (transfer T V U) := by
  classical
  have hTS : T \ S = T := by
    ext x
    exact ⟨fun hx => (Finset.mem_sdiff.mp hx).1,
      fun hx => Finset.mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp hD.symm hx⟩⟩
  have hST : S \ T = S := by
    ext x
    exact ⟨fun hx => (Finset.mem_sdiff.mp hx).1,
      fun hx => Finset.mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp hD hx⟩⟩
  have hCards := ω.card_eq S T hS hT
  have hcount' : (S \ X).card < (T \ Y).card := by
    rw [Finset.card_sdiff_of_subset hX, Finset.card_sdiff_of_subset hY]
    have := Finset.card_le_card hX
    have := Finset.card_le_card hY
    omega
  obtain ⟨P,Q,hP,hQ,hPQ,hOne,hValidT,hValidS,hGain⟩ :=
    exact_one_exchange ω hT hS
      (A:=T) (B:=S) (T:=T \ Y) (F:=S \ X)
      (by rw [hTS]; exact Finset.sdiff_subset)
      (by rw [hST]; exact Finset.sdiff_subset) hcount'
  rw [hST] at hQ hOne
  have hP' : P ⊆ T := hP.trans Finset.sdiff_subset
  have hEq1 : S \ (S \ X) = X := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · intro hh
      by_contra hn
      exact hh.2 ⟨hh.1,hn⟩
    · intro hh
      exact ⟨hX hh,fun hn => hn.2 hh⟩
  rw [hEq1] at hOne
  have hEq2 : X \ (S \ Q) = Q ∩ X := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · intro hh
      exact ⟨by_contra fun hn => hh.2 ⟨hX hh.1,hn⟩,hh.1⟩
    · exact fun hh => ⟨hh.2,fun hn => hn.2 hh.1⟩
  have hA : transfer S (S \ Q) (T \ P) = transfer T P Q := by
    ext x
    simp only [transfer,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨hx,hn⟩|h)
      · exact Or.inr (by_contra fun hh => hn ⟨hx,hh⟩)
      · exact Or.inl h
    · rintro (h|h)
      · exact Or.inr h
      · exact Or.inl ⟨hQ h,fun hh => hh.2 h⟩
  have hB : transfer T (T \ P) (S \ Q) = transfer S Q P := by
    ext x
    simp only [transfer,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨hx,hn⟩|h)
      · exact Or.inr (by_contra fun hh => hn ⟨hx,hh⟩)
      · exact Or.inl h
    · rintro (h|h)
      · exact Or.inr h
      · exact Or.inl ⟨hP' h,fun hh => hh.2 h⟩
  refine ⟨S \ Q,T \ P,Finset.sdiff_subset,Finset.sdiff_subset,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hQ,Finset.card_sdiff_of_subset hP',hCards,hPQ]
  · rwa [hEq2]
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨hY hx,fun hp => (Finset.mem_sdiff.mp (hP hp)).2 hx⟩
  · rwa [hA]
  · rwa [hB]
  · rw [hA,hB]
    linarith

/-- At an optimum partition the same exchanges preserve total score. -/
theorem exact_one_complement_optimal (ω : Valuation E) {S T X Y : Finset E}
    (hS : ω.valid S) (hT : ω.valid T) (hD : Disjoint S T)
    (hX : X ⊆ S) (hY : Y ⊆ T) (hcount : Y.card < X.card)
    (hOpt : ∀ S' T', Disjoint S' T' → S' ∪ T' = S ∪ T →
      ω.valid S' → ω.valid T' → ω.value S' + ω.value T' ≤ ω.value S + ω.value T) :
    ∃ U V : Finset E,
      U ⊆ S ∧ V ⊆ T ∧ U.card = V.card ∧ (X \ U).card = 1 ∧ Y ⊆ V ∧
      ω.valid (transfer S U V) ∧ ω.valid (transfer T V U) ∧
      ω.value S + ω.value T = ω.value (transfer S U V) + ω.value (transfer T V U) := by
  obtain ⟨U,V,hU,hV,hc,ho,hy,hvs,hvt,hgain⟩ :=
    exact_one_complement ω hS hT hD hX hY hcount
  have hd : Disjoint (transfer S U V) (transfer T V U) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [transfer,Finset.mem_union,Finset.mem_sdiff] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Finset.disjoint_left.mp hD hx.1 hy.1
    · exact hx.2 hy
    · exact hy.2 hx
    · exact Finset.disjoint_left.mp hD (hU hy) (hV hx)
  have hu : transfer S U V ∪ transfer T V U = S ∪ T := by
    ext x
    simp only [transfer,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ((hx|hx)|(hx|hx))
      · exact Or.inl hx.1
      · exact Or.inr (hV hx)
      · exact Or.inr hx.1
      · exact Or.inl (hU hx)
    · rintro (hx|hx)
      · by_cases h : x ∈ U
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inl ⟨hx,h⟩)
      · by_cases h : x ∈ V
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl ⟨hx,h⟩)
  exact ⟨U,V,hU,hV,hc,ho,hy,hvs,hvt,le_antisymm hgain (hOpt _ _ hd hu hvs hvt)⟩

end ValuedExchange

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E] [Fintype E]

/-- The real-valued score extraction preserves inequalities on the finite domain. -/
theorem unbotD_zero_add_le (a b c d : WithBot ℝ)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥) (hd : d ≠ ⊥) :
    a.unbotD 0 + b.unbotD 0 ≤ c.unbotD 0 + d.unbotD 0 ↔ a+b ≤ c+d := by
  lift a to ℝ using ha
  lift b to ℝ using hb
  lift c to ℝ using hc
  lift d to ℝ using hd
  simp only [WithBot.unbotD_coe, ← WithBot.coe_add, WithBot.coe_le_coe]

/-- A real-or-minus-infinity presentation, with arbitrary values away from
rank-r finite sets ignored. The axioms are the finite-domain symmetric
valuated matroid exchange inequalities. -/
def FiniteSupport (w : Finset E → WithBot ℝ) (r : ℕ) (S : Finset E) : Prop :=
  S.card = r ∧ w S ≠ ⊥

def WithBotExchangeAxiom (w : Finset E → WithBot ℝ) (r : ℕ) : Prop :=
  ∀ A B, FiniteSupport w r A → FiniteSupport w r B → ∀ x ∈ A \ B,
    ∃ y ∈ B \ A,
      FiniteSupport w r (swap A x y) ∧ FiniteSupport w r (swap B y x) ∧
      w A + w B ≤ w (swap A x y) + w (swap B y x)

def Valuation.ofWithBot (w : Finset E → WithBot ℝ) (r : ℕ)
    (hEx : WithBotExchangeAxiom w r) : Valuation E where
  valid := FiniteSupport w r
  value := fun S => (w S).unbotD 0
  card_eq := fun _ _ ha hb => ha.1.trans hb.1.symm
  exchange := by
    intro A B hA hB x hx
    obtain ⟨y,hy,hA',hB',hle⟩ := hEx A B hA hB x hx
    exact ⟨y,hy,hA',hB',(unbotD_zero_add_le _ _ _ _ hA.2 hB.2 hA'.2 hB'.2).mpr hle⟩

/-- Literal minus-infinity version of exact-one exchange. -/
theorem withBot_exact_one_exchange (w : Finset E → WithBot ℝ) (r : ℕ)
    (hEx : WithBotExchangeAxiom w r) {A B T F : Finset E}
    (hA : FiniteSupport w r A) (hB : FiniteSupport w r B)
    (hT : T ⊆ A \ B) (hF : F ⊆ B \ A)
    (hcount : F.card < T.card) :
    ∃ U V : Finset E,
      U ⊆ T ∧ V ⊆ B \ A ∧ U.card = V.card ∧
      (V ∩ ((B \ A) \ F)).card = 1 ∧
      FiniteSupport w r (transfer A U V) ∧ FiniteSupport w r (transfer B V U) ∧
      w A + w B ≤ w (transfer A U V) + w (transfer B V U) := by
  let ω := Valuation.ofWithBot w r hEx
  obtain ⟨U,V,hU,hV,hc,ho,ha,hb,hg⟩ := exact_one_exchange ω hA hB hT hF hcount
  exact ⟨U,V,hU,hV,hc,ho,ha,hb,(unbotD_zero_add_le _ _ _ _ hA.2 hB.2 ha.2 hb.2).mp hg⟩

/-- The all-initial-pairs extension of Proposition 5.10 in its literal
real-or-minus-infinity notation. -/
theorem withBot_exact_one_complement (w : Finset E → WithBot ℝ) (r : ℕ)
    (hEx : WithBotExchangeAxiom w r) {S T X Y : Finset E}
    (hS : FiniteSupport w r S) (hT : FiniteSupport w r T) (hD : Disjoint S T)
    (hX : X ⊆ S) (hY : Y ⊆ T) (hcount : Y.card < X.card) :
    ∃ U V : Finset E,
      U ⊆ S ∧ V ⊆ T ∧ U.card = V.card ∧ (X \ U).card = 1 ∧ Y ⊆ V ∧
      FiniteSupport w r (transfer S U V) ∧ FiniteSupport w r (transfer T V U) ∧
      w S + w T ≤ w (transfer S U V) + w (transfer T V U) := by
  let ω := Valuation.ofWithBot w r hEx
  obtain ⟨U,V,hU,hV,hc,ho,hy,hs,ht,hg⟩ := exact_one_complement ω hS hT hD hX hY hcount
  exact ⟨U,V,hU,hV,hc,ho,hy,hs,ht,(unbotD_zero_add_le _ _ _ _ hS.2 hT.2 hs.2 ht.2).mp hg⟩

end ValuedExchange

#print axioms ValuedExchange.exact_one_complement
#print axioms ValuedExchange.exact_one_complement_optimal
#print axioms ValuedExchange.Valuation.ofWithBot
#print axioms ValuedExchange.withBot_exact_one_exchange
#print axioms ValuedExchange.withBot_exact_one_complement
