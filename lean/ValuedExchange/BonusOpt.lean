import ValuedExchange.Opt
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace ValuedExchange
universe u
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem promote_bonus_opt (P : Pool E) (ω : Valuation E) {I J : Finset E}
    (hOpt : PartitionOpt (P.redVal ω) (P.blueVal ω) P.free I J)
    (g : E) (hg : g ∈ P.blueFixed)
    (hStrict : ∀ X Y : Finset E, Disjoint X Y →
      X ∪ Y = (P.promote g hg).free →
      ((P.promote g hg).redVal ω).valid X → ((P.promote g hg).blueVal ω).valid Y →
      g ∈ X →
      ((P.promote g hg).redVal ω).value X + ((P.promote g hg).blueVal ω).value Y <
        (P.redVal ω).value I + (P.blueVal ω).value J) :
    ∃ ε : ℝ, 0 < ε ∧
      PartitionOpt (((P.promote g hg).redVal ω).priced (bonus g ε))
        ((P.promote g hg).blueVal ω) (P.promote g hg).free I (insert g J) := by
  classical
  rcases hOpt with ⟨hD,hcover,hI,hJ,hmax⟩
  have hIF := (Pool.red_valid _ _ _).mp hI
  have hJF := (Pool.blue_valid _ _ _).mp hJ
  have hgI : g ∉ I := fun hh => Finset.disjoint_left.mp P.free_blue (hIF.1 hh) hg
  let P' := P.promote g hg
  have hfull := P.promote_partition g hg hD hcover
  have hI' : (P'.redVal ω).valid I :=
    (Pool.red_valid _ _ _).mpr ⟨(P'.free_subsets hfull.2).1, by simpa [P'] using hIF.2⟩
  have hJ' : (P'.blueVal ω).valid (insert g J) :=
    (Pool.blue_valid _ _ _).mpr ⟨(P'.free_subsets hfull.2).2,
      by simpa [P',Pool.promote_blue_insert] using hJF.2⟩
  let q := (P.redVal ω).value I + (P.blueVal ω).value J
  have hcur : (P'.redVal ω).value I + (P'.blueVal ω).value (insert g J) = q := by
    simp [P',q,Pool.promote_blue_insert]
  let pred : Finset E × Finset E → Prop := fun z =>
    Disjoint z.1 z.2 ∧ z.1 ∪ z.2 = P'.free ∧
    (P'.redVal ω).valid z.1 ∧ (P'.blueVal ω).valid z.2 ∧ g ∈ z.1
  let f : Finset E × Finset E → ℝ := fun z =>
    (P'.redVal ω).value z.1 + (P'.blueVal ω).value z.2
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ z, pred z → f z + ε ≤ q := by
    by_cases hex : ∃ z, pred z
    · obtain ⟨z,hz,hbest⟩ := exists_best pred f hex
      rcases hz with ⟨hzD,hzC,hzI,hzJ,hzg⟩
      have hlt : f z < q := hStrict z.1 z.2 hzD hzC hzI hzJ hzg
      refine ⟨(q-f z)/2, by linarith, ?_⟩
      intro z' hz'
      have hh := hbest z' hz'
      linarith
    · exact ⟨1, by norm_num, fun z hz => (hex ⟨z,hz⟩).elim⟩
  obtain ⟨ε,hε,hεgap⟩ := hgap
  refine ⟨ε,hε, hfull.1,hfull.2,hI',hJ',?_⟩
  intro X Y hXY hXYcover hX hY
  simp only [priced_valid] at hX
  have hNewCur : ((P'.redVal ω).priced (bonus g ε)).value I + (P'.blueVal ω).value (insert g J) = q := by
    rw [priced_value,bonus_sum]
    simp only [ite_eq_right hgI, add_zero]
    exact hcur
  change ((P'.redVal ω).priced (bonus g ε)).value X + (P'.blueVal ω).value Y ≤
    ((P'.redVal ω).priced (bonus g ε)).value I + (P'.blueVal ω).value (insert g J)
  rw [hNewCur,priced_value,bonus_sum]
  by_cases hxg : g ∈ X
  · rw [ite_eq_left hxg]
    have hh := hεgap (X,Y) ⟨hXY,hXYcover,hX,hY,hxg⟩
    change (P'.redVal ω).value X + (P'.blueVal ω).value Y + ε ≤ q at hh
    linarith
  · rw [ite_eq_right hxg,add_zero]
    have hpart := P.promote_other_partition hg hXY hXYcover hxg
    have hXV := (Pool.red_valid _ _ _).mp hX
    have hYV := (Pool.blue_valid _ _ _).mp hY
    have hXold : (P.redVal ω).valid X := (Pool.red_valid _ _ _).mpr
      ⟨(P.free_subsets hpart.2.1).1, by simpa [P'] using hXV.2⟩
    have hYold : (P.blueVal ω).valid (Y.erase g) := (Pool.blue_valid _ _ _).mpr
      ⟨(P.free_subsets hpart.2.1).2, by rw [← hpart.2.2]; exact hYV.2⟩
    have hh := hmax X (Y.erase g) hpart.1 hpart.2.1 hXold hYold
    change _ ≤ q at hh
    simp only [Pool.red_value, Pool.blue_value] at hh ⊢
    rw [show P'.red X = P.red X by rfl, show P'.blue Y = P.blue (Y.erase g) from hpart.2.2]
    exact hh

end ValuedExchange

#print axioms ValuedExchange.promote_bonus_opt
