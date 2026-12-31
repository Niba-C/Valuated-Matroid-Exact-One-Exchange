import ValuedExchange.Pool
import Mathlib.Data.Fintype.Prod

open scoped BigOperators
namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E] [Fintype E]

theorem exists_partition_opt (V W : Valuation E) (S I J : Finset E)
    (hD : Disjoint I J) (hcover : I ∪ J = S)
    (hI : V.valid I) (hJ : W.valid J) :
    ∃ X Y, PartitionOpt V W S X Y ∧ V.value I + W.value J ≤ V.value X + W.value Y := by
  let pred : Finset E × Finset E → Prop := fun p =>
    Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S ∧ V.valid p.1 ∧ W.valid p.2
  let f : Finset E × Finset E → ℝ := fun p => V.value p.1 + W.value p.2
  obtain ⟨⟨X,Y⟩, h, hbest⟩ := exists_best pred f ⟨(I,J),hD,hcover,hI,hJ⟩
  rcases h with ⟨hX,hY,hVX,hWY⟩
  refine ⟨X,Y,⟨hX,hY,hVX,hWY,?_⟩,hbest (I,J) ⟨hD,hcover,hI,hJ⟩⟩
  intro U V' hDUV hUV hU hV'
  exact hbest (U,V') ⟨hDUV,hUV,hU,hV'⟩

theorem goal_of_promoted_allocation (P : Pool E) (ω : Valuation E)
    {A B T F I J : Finset E}
    (hAB : Disjoint A B) (hA : ω.valid A)
    (hRed : P.redFixed = A \ T) (hBlue : P.blueFixed = B \ F)
    (hTotal : P.total = A ∪ B)
    (g : E) (hg : g ∈ P.blueFixed)
    (hD : Disjoint I J) (hcover : I ∪ J = (P.promote g hg).free)
    (hI : ((P.promote g hg).redVal ω).valid I)
    (hJ : ((P.promote g hg).blueVal ω).valid J)
    (hgI : g ∈ I)
    (hValue : ω.value A + ω.value B ≤
      ((P.promote g hg).redVal ω).value I + ((P.promote g hg).blueVal ω).value J) :
    Goal ω A B T F := by
  have hp := (P.promote g hg).full_partition hD hcover
  rw [Pool.promote_total, hTotal] at hp
  have hIV := (Pool.red_valid _ _ _).mp hI
  have hJV := (Pool.blue_valid _ _ _).mp hJ
  refine goal_of_partition hAB hp.1 hp.2 hA hIV.2 hJV.2 ?_ ?_ hValue
  · intro x hx
    rw [Pool.promote_red, Pool.red, hRed]
    exact Finset.mem_union.mpr (Or.inr hx)
  · rw [Pool.promote_red, Pool.red, ← hBlue]
    have he : (I ∪ P.redFixed) ∩ P.blueFixed = {g} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hi | hr,hb⟩
        · have hx := hIV.1 hi
          rw [Pool.promote_free] at hx
          rcases Finset.mem_insert.mp hx with he | hf
          · exact he
          · exact False.elim (Finset.disjoint_left.mp P.free_blue hf hb)
        · exact False.elim (Finset.disjoint_left.mp P.red_blue hr hb)
      · rintro rfl
        exact ⟨Or.inl hgI,hg⟩
    rw [he]
    simp

def bonus (g : E) (ε : ℝ) (x : E) : ℝ := if x = g then ε else 0

theorem bonus_sum (g : E) (ε : ℝ) (I : Finset E) :
    (∑ x ∈ I, bonus g ε x) = if g ∈ I then ε else 0 := by
  classical
  by_cases hg : g ∈ I
  · rw [ite_eq_left hg, Finset.sum_eq_single g]
    · simp [bonus]
    · intro b _ hb
      simp [bonus,hb]
    · exact fun h => (h hg).elim
  · rw [ite_eq_right hg]
    exact Finset.sum_eq_zero (by
      intro b hb
      have he : b ≠ g := fun he => hg (he ▸ hb)
      simp [bonus,he])

end ValuedExchange

#print axioms ValuedExchange.exists_partition_opt
#print axioms ValuedExchange.goal_of_promoted_allocation
#print axioms ValuedExchange.bonus_sum
