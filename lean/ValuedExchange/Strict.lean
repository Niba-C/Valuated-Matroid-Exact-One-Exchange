import ValuedExchange.Pool
import ValuedExchange.Chart
import ValuedExchange.Opt

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E]

theorem global_gain_cap {V : Valuation E} {I : Finset E} {p : E → ℝ}
    (hMax : GlobalMax (V.priced p) I) {u v : E} (hu : u ∈ I) (hv : v ∉ I)
    (hSw : V.valid (swap I u v)) :
    gain V I u v + p v - p u ≤ 0 := by
  rw [← priced_gain V p hu hv, gain, sub_nonpos]
  exact hMax.2 _ hSw

namespace Pool

theorem red_gain (P : Pool E) (ω : Valuation E) {I : Finset E} {a b : E}
    (ha : a ∈ I) (hI : I ⊆ P.free) :
    gain (P.redVal ω) I a b = gain ω (P.red I) a b := by
  simp only [gain,red_value, P.red_swap ha hI]

theorem blue_gain (P : Pool E) (ω : Valuation E) {J : Finset E} {a b : E}
    (ha : a ∈ J) (hJ : J ⊆ P.free) :
    gain (P.blueVal ω) J a b = gain ω (P.blue J) a b := by
  simp only [gain,blue_value, P.blue_swap ha hJ]

theorem promote_red_gain (P : Pool E) (ω : Valuation E) (g : E)
    (hg : g ∈ P.blueFixed) (I : Finset E) (a b : E) :
    gain ((P.promote g hg).redVal ω) I a b = gain (P.redVal ω) I a b := rfl

theorem swap_insert_of_ne {I : Finset E} {g a b : E} (ha : a ≠ g) :
    swap (insert g I) a b = insert g (swap I a b) := by
  ext z
  by_cases he : z = a
  · subst z
    simp [swap,ha]
  · simp [swap,he]
    tauto

theorem promote_blue_gain_old (P : Pool E) (ω : Valuation E) (g : E)
    (hg : g ∈ P.blueFixed) (J : Finset E) {a b : E} (ha : a ≠ g) :
    gain ((P.promote g hg).blueVal ω) (insert g J) a b = gain (P.blueVal ω) J a b := by
  simp only [gain,blue_value,swap_insert_of_ne ha,P.promote_blue_insert]

theorem promote_blue_swap_special (P : Pool E) {g : E} (hg : g ∈ P.blueFixed)
    {J : Finset E} (hng : g ∉ J) (a : E) :
    (P.promote g hg).blue (swap (insert g J) g a) = swap (P.blue J) g a := by
  rw [show swap (insert g J) g a = insert a J from by simp [swap,hng]]
  ext z
  simp only [blue, promote_blueFixed, swap, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases he : z = g
  · subst z
    simp [hng]
  · simp [he]
    tauto

theorem promote_blue_gain_special (P : Pool E) (ω : Valuation E) {g : E}
    (hg : g ∈ P.blueFixed) {J : Finset E} (hng : g ∉ J) (a : E) :
    gain ((P.promote g hg).blueVal ω) (insert g J) g a =
      gain ω (P.blue J) g a := by
  simp only [gain,blue_value,P.promote_blue_swap_special hg hng,
    P.promote_blue_insert]

end Pool

/-- The enlarged priced pair with a positive bonus on the special element
makes every original tight arc nonincreasing in the price offset. -/
theorem offset_nonincrease (P : Pool E) (ω : Valuation E) {I J : Finset E}
    (hD : Disjoint I J) (hcover : I ∪ J = P.free)
    (g : E) (hg : g ∈ P.blueFixed) (ε : ℝ) (p pg : E → ℝ)
    (hRed : GlobalMax ((((P.promote g hg).redVal ω).priced (bonus g ε)).priced pg) I)
    (hBlue : GlobalMax (((P.promote g hg).blueVal ω).priced pg) (insert g J)) :
    ∀ a b, chartTight (P.redVal ω) (P.blueVal ω) I J p a b →
      pg b - p b ≤ pg a - p a := by
  have hsub := P.free_subsets hcover
  have hgFree : g ∉ P.free := fun h => Finset.disjoint_left.mp P.free_blue h hg
  have hngI : g ∉ I := fun h => hgFree (hsub.1 h)
  have hngJ : g ∉ J := fun h => hgFree (hsub.2 h)
  intro a b hab
  have hEq := hab.2
  rcases hab.1 with ⟨ha,hb,hval⟩ | ⟨ha,hb,hval⟩
  · have hbI := Finset.disjoint_left.mp hD.symm hb
    have hag : a ≠ g := fun h => hngI (h ▸ ha)
    have hbg : b ≠ g := fun h => hngJ (h ▸ hb)
    have hSw : (((P.promote g hg).redVal ω).priced (bonus g ε)).valid (swap I a b) := by
      change (swap I a b ⊆ (P.promote g hg).free ∧ ω.valid ((P.promote g hg).red (swap I a b)))
      exact ⟨swap_subset (fun x hx => Finset.mem_insert.mpr (Or.inr (hsub.1 hx)))
        (Finset.mem_insert.mpr (Or.inr (hsub.2 hb))), ((Pool.red_valid _ _ _).mp hval).2⟩
    have hcap := global_gain_cap hRed ha hbI hSw
    rw [priced_gain _ _ ha hbI, P.promote_red_gain ω g hg] at hcap
    simp only [bonus, ite_eq_right hag, ite_eq_right hbg, add_zero, sub_zero] at hcap
    rw [chartAdjusted,chart_weight_red ha] at hEq
    linarith
  · have hag : a ≠ g := fun h => hngJ (h ▸ ha)
    have hbJ : b ∉ insert g J := by
      intro h
      rcases Finset.mem_insert.mp h with he | hm
      · exact hngI (he ▸ hb)
      · exact Finset.disjoint_left.mp hD hb hm
    have hSw : ((P.promote g hg).blueVal ω).valid (swap (insert g J) a b) := by
      apply (Pool.blue_valid _ _ _).mpr
      refine ⟨swap_subset ?_ (Finset.mem_insert.mpr (Or.inr (hsub.1 hb))),?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with he | hm
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (hsub.2 hm))
      · rw [Pool.swap_insert_of_ne hag, P.promote_blue_insert]
        exact ((Pool.blue_valid _ _ _).mp hval).2
    have hcap := global_gain_cap hBlue (Finset.mem_insert.mpr (Or.inr ha)) hbJ hSw
    rw [P.promote_blue_gain_old ω g hg J hag] at hcap
    rw [chartAdjusted,chart_weight_blue hD ha] at hEq
    linarith

/-- Incident special arcs at a red label in the chosen tight component have
strictly negative adjusted raw gain after shifting the enlarged price. -/
theorem special_caps_of_offset (P : Pool E) (ω : Valuation E) {I J : Finset E}
    (hD : Disjoint I J) (hcover : I ∪ J = P.free)
    (g : E) (hg : g ∈ P.blueFixed) {ε : ℝ} (hε : 0 < ε)
    (p pg : E → ℝ) (d0 : ℝ) {a : E} (ha : a ∈ I)
    (hd : pg a - p a = d0)
    (hRed : GlobalMax ((((P.promote g hg).redVal ω).priced (bonus g ε)).priced pg) I)
    (hBlue : GlobalMax (((P.promote g hg).blueVal ω).priced pg) (insert g J)) :
    (ω.valid (swap (P.red I) a g) →
      gain ω (P.red I) a g + (pg g - d0 + ε/2) - p a < 0) ∧
    (ω.valid (swap (P.blue J) g a) →
      gain ω (P.blue J) g a + p a - (pg g - d0 + ε/2) < 0) := by
  have hsub := P.free_subsets hcover
  have hgFree : g ∉ P.free := fun h => Finset.disjoint_left.mp P.free_blue h hg
  have hngI : g ∉ I := fun h => hgFree (hsub.1 h)
  have hngJ : g ∉ J := fun h => hgFree (hsub.2 h)
  have hag : a ≠ g := fun h => hngI (h ▸ ha)
  constructor
  · intro hvalid
    have hsw : (((P.promote g hg).redVal ω).priced (bonus g ε)).valid (swap I a g) := by
      change swap I a g ⊆ (P.promote g hg).free ∧ ω.valid ((P.promote g hg).red (swap I a g))
      refine ⟨swap_subset (fun x hx => Finset.mem_insert.mpr (Or.inr (hsub.1 hx)))
        (by simp),?_⟩
      rw [Pool.promote_red,P.red_swap ha hsub.1]
      exact hvalid
    have hcap := global_gain_cap hRed ha hngI hsw
    rw [priced_gain _ _ ha hngI, P.promote_red_gain ω g hg, P.red_gain ω ha hsub.1] at hcap
    simp [bonus,hag] at hcap
    linarith
  · intro hvalid
    have hanJ : a ∉ insert g J := by
      intro h
      rcases Finset.mem_insert.mp h with he | hm
      · exact hag he
      · exact Finset.disjoint_left.mp hD ha hm
    have hsw : ((P.promote g hg).blueVal ω).valid (swap (insert g J) g a) := by
      apply (Pool.blue_valid _ _ _).mpr
      refine ⟨swap_subset ?_ (Finset.mem_insert.mpr (Or.inr (hsub.1 ha))),?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with he | hm
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (hsub.2 hm))
      · rw [P.promote_blue_swap_special hg hngJ]
        exact hvalid
    have hcap := global_gain_cap hBlue (by simp : g ∈ insert g J) hanJ hsw
    rw [P.promote_blue_gain_special ω hg hngJ] at hcap
    linarith

end ValuedExchange

#print axioms ValuedExchange.offset_nonincrease
#print axioms ValuedExchange.special_caps_of_offset
