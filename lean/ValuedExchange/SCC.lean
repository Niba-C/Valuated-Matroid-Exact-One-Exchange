import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ValuedExchange.SCC

variable {E : Type*} [DecidableEq E]

def same (R : E → E → Prop) (a b : E) : Prop :=
  Relation.ReflTransGen R a b ∧ Relation.ReflTransGen R b a

theorem same_refl (R : E → E → Prop) (a : E) : same R a a :=
  ⟨.refl, .refl⟩

theorem same_symm {R : E → E → Prop} {a b : E} (h : same R a b) :
    same R b a := ⟨h.2, h.1⟩

theorem same_trans {R : E → E → Prop} {a b c : E}
    (h : same R a b) (h' : same R b c) : same R a c :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem same_of_two_arcs {R : E → E → Prop} {a b : E}
    (h : R a b) (h' : R b a) : same R a b :=
  ⟨Relation.ReflTransGen.single h, Relation.ReflTransGen.single h'⟩

theorem same_of_bridge {R : E → E → Prop} {z a b : E}
    (ha : same R z a) (hb : R a b) (hc : R b z) : same R z b :=
  ⟨ha.1.trans (Relation.ReflTransGen.single hb), Relation.ReflTransGen.single hc⟩

theorem reach_nonincrease {R : E → E → Prop} {d : E → ℝ}
    (h : ∀ a b, R a b → d b ≤ d a) {a b : E}
    (p : Relation.ReflTransGen R a b) : d b ≤ d a := by
  induction p with
  | refl => exact le_rfl
  | tail h₁ h₂ ih => exact le_trans (h _ _ h₂) ih

theorem same_eq_of_nonincrease {R : E → E → Prop} {d : E → ℝ}
    (h : ∀ a b, R a b → d b ≤ d a) {a b : E} (hab : same R a b) :
    d b = d a :=
  le_antisymm (reach_nonincrease h hab.1) (reach_nonincrease h hab.2)

noncomputable def part (R : E → E → Prop) (z : E) (T : Finset E) : Finset E := by
  classical
  exact T.filter (same R z)

@[simp] theorem mem_part {R : E → E → Prop} {z a : E} {T : Finset E} :
    a ∈ part R z T ↔ a ∈ T ∧ same R z a := by
  classical
  simp [part]

theorem part_subset (R : E → E → Prop) (z : E) (T : Finset E) :
    part R z T ⊆ T := by
  intro a ha
  exact (mem_part.mp ha).1

theorem part_disjoint_class (R : E → E → Prop) {x y : E}
    (hxy : ¬ same R x y) (P : Finset E) :
    part R y P = part R y (P \ part R x P) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨haP, hya⟩ := mem_part.mp ha
    refine mem_part.mpr ⟨Finset.mem_sdiff.mpr ⟨haP, ?_⟩, hya⟩
    intro hxa
    exact hxy (same_trans (mem_part.mp hxa).2 (same_symm hya))
  · intro ha
    obtain ⟨haP, hya⟩ := mem_part.mp ha
    exact mem_part.mpr ⟨(Finset.mem_sdiff.mp haP).1, hya⟩

/-- Some equivalence component has more red than blue elements. -/
theorem exists_more_red (R : E → E → Prop) (T F : Finset E)
    (hcard : F.card < T.card) :
    ∃ z ∈ T, (part R z F).card < (part R z T).card := by
  classical
  have aux : ∀ n : ℕ, ∀ T F : Finset E, T.card = n →
      F.card < T.card → ∃ z ∈ T, (part R z F).card < (part R z T).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T F hn hcard
      have hTpos : 0 < T.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hTpos
      by_cases hxCard : (part R x F).card < (part R x T).card
      · exact ⟨x, hx, hxCard⟩
      · let T' := T \ part R x T
        let F' := F \ part R x F
        have hpT : 0 < (part R x T).card :=
          Finset.card_pos.mpr ⟨x, mem_part.mpr ⟨hx, same_refl R x⟩⟩
        have hsubT : T'.card + (part R x T).card = T.card := by
          exact Finset.card_sdiff_add_card_eq_card (part_subset R x T)
        have hsubF : F'.card + (part R x F).card = F.card := by
          exact Finset.card_sdiff_add_card_eq_card (part_subset R x F)
        have hdec : T'.card < n := by omega
        have hcard' : F'.card < T'.card := by omega
        obtain ⟨y, hy, hyCard⟩ := ih T'.card hdec T' F' rfl hcard'
        have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
        have hxy : ¬ same R x y := by
          intro h
          exact (Finset.mem_sdiff.mp hy).2 (mem_part.mpr ⟨hyT, h⟩)
        have hEqT := part_disjoint_class R hxy T
        have hEqF := part_disjoint_class R hxy F
        refine ⟨y, hyT, ?_⟩
        change (part R y F).card < (part R y T).card
        rw [hEqT, hEqF]
        exact hyCard
  exact aux T.card T F rfl hcard

end ValuedExchange.SCC

#print axioms ValuedExchange.SCC.exists_more_red
#print axioms ValuedExchange.SCC.same_eq_of_nonincrease
#print axioms ValuedExchange.SCC.same_of_bridge
