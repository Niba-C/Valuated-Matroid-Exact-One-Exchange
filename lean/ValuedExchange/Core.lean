import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace ValuedExchange

universe u

variable {E : Type u} [DecidableEq E]

def swap (I : Finset E) (u v : E) : Finset E :=
  insert v (I.erase u)

def transfer (I U V : Finset E) : Finset E :=
  (I \ U) ∪ V

structure Valuation (E : Type u) [DecidableEq E] where
  valid : Finset E → Prop
  value : Finset E → ℝ
  card_eq : ∀ A B, valid A → valid B → A.card = B.card
  exchange : ∀ A B, valid A → valid B → ∀ x ∈ A \ B,
    ∃ y ∈ B \ A,
      valid (swap A x y) ∧ valid (swap B y x) ∧
      value A + value B ≤ value (swap A x y) + value (swap B y x)

def gain (V : Valuation E) (I : Finset E) (u v : E) : ℝ :=
  V.value (swap I u v) - V.value I

def GainEdge (V : Valuation E) (I : Finset E) (u v : E) : Prop :=
  u ∈ I ∧ v ∉ I ∧ V.valid (swap I u v)

theorem swap_sum (p : E → ℝ) {A : Finset E} {x y : E}
    (hx : x ∈ A) (hy : y ∉ A) :
    (∑ z ∈ swap A x y, p z) = (∑ z ∈ A, p z) - p x + p y := by
  have hne : y ∉ A.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  unfold swap
  rw [Finset.sum_insert hne]
  have he := Finset.sum_erase_add A p hx
  linarith

theorem swap_subset {I S : Finset E} {u v : E} (h : I ⊆ S) (hv : v ∈ S) :
    swap I u v ⊆ S := by
  intro z hz
  simp only [swap, Finset.mem_insert, Finset.mem_erase] at hz
  rcases hz with rfl | hz
  · exact hv
  · exact h hz.2

theorem swap_union_fixed {I C : Finset E} {x y : E} (hx : x ∉ C) :
    swap (I ∪ C) x y = swap I x y ∪ C := by
  ext z
  by_cases hz : z = x
  · subst z
    simp [swap, hx]
  · simp [swap, hz]

def Valuation.priced (V : Valuation E) (p : E → ℝ) : Valuation E where
  valid := V.valid
  value := fun I => V.value I + ∑ z ∈ I, p z
  card_eq := V.card_eq
  exchange := by
    intro A B ha hb x hx
    obtain ⟨y, hy, hA, hB, hval⟩ := V.exchange A B ha hb x hx
    refine ⟨y, hy, hA, hB, ?_⟩
    have hx' := Finset.mem_sdiff.mp hx
    have hy' := Finset.mem_sdiff.mp hy
    rw [swap_sum p hx'.1 hy'.2, swap_sum p hy'.1 hx'.2]
    linarith

@[simp] theorem priced_valid (V : Valuation E) (p : E → ℝ) (I : Finset E) :
    (V.priced p).valid I ↔ V.valid I := Iff.rfl

@[simp] theorem priced_value (V : Valuation E) (p : E → ℝ) (I : Finset E) :
    (V.priced p).value I = V.value I + ∑ z ∈ I, p z := rfl

theorem priced_gain (V : Valuation E) (p : E → ℝ) {I : Finset E} {u v : E}
    (hu : u ∈ I) (hv : v ∉ I) :
    gain (V.priced p) I u v = gain V I u v + p v - p u := by
  simp only [gain, priced_value, swap_sum p hu hv]
  linarith

def Valuation.cond (V : Valuation E) (S C : Finset E) (hSC : Disjoint S C) :
    Valuation E where
  valid := fun I => I ⊆ S ∧ V.valid (I ∪ C)
  value := fun I => V.value (I ∪ C)
  card_eq := by
    intro A B ha hb
    have hA : Disjoint A C := Disjoint.mono_left ha.1 hSC
    have hB : Disjoint B C := Disjoint.mono_left hb.1 hSC
    have hc := V.card_eq (A ∪ C) (B ∪ C) ha.2 hb.2
    rw [Finset.card_union_of_disjoint hA, Finset.card_union_of_disjoint hB] at hc
    omega
  exchange := by
    intro A B ha hb x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hxc : x ∉ C := fun hc => Finset.disjoint_left.mp hSC (ha.1 hx'.1) hc
    have hxfull : x ∈ (A ∪ C) \ (B ∪ C) := by
      simp [hx'.1, hx'.2, hxc]
    obtain ⟨y, hy, hA, hB, hval⟩ := V.exchange (A ∪ C) (B ∪ C) ha.2 hb.2 x hxfull
    have hyfull := Finset.mem_sdiff.mp hy
    have hyc : y ∉ C := fun hc => hyfull.2 (Finset.mem_union.mpr (Or.inr hc))
    have hyb : y ∈ B := (Finset.mem_union.mp hyfull.1).resolve_right hyc
    have hya : y ∉ A := fun ha => hyfull.2 (Finset.mem_union.mpr (Or.inl ha))
    have hy' : y ∈ B ∧ y ∉ A ∧ y ∉ C := ⟨hyb, hya, hyc⟩
    refine ⟨y, Finset.mem_sdiff.mpr ⟨hy'.1, hy'.2.1⟩,
      ⟨swap_subset ha.1 (hb.1 hy'.1), ?_⟩,
      ⟨swap_subset hb.1 (ha.1 hx'.1), ?_⟩, ?_⟩
    · rw [swap_union_fixed hxc] at hA
      exact hA
    · rw [swap_union_fixed hy'.2.2] at hB
      exact hB
    · rw [swap_union_fixed hxc, swap_union_fixed hy'.2.2] at hval
      exact hval

@[simp] theorem cond_valid (V : Valuation E) (S C : Finset E) (hSC : Disjoint S C)
    (I : Finset E) : (V.cond S C hSC).valid I ↔ I ⊆ S ∧ V.valid (I ∪ C) := Iff.rfl

@[simp] theorem cond_value (V : Valuation E) (S C : Finset E) (hSC : Disjoint S C)
    (I : Finset E) : (V.cond S C hSC).value I = V.value (I ∪ C) := rfl

def GlobalMax (V : Valuation E) (I : Finset E) : Prop :=
  V.valid I ∧ ∀ J, V.valid J → V.value J ≤ V.value I

def LocalMax (V : Valuation E) (I : Finset E) : Prop :=
  V.valid I ∧ ∀ u ∈ I, ∀ v ∉ I, V.valid (swap I u v) →
    V.value (swap I u v) ≤ V.value I

def PartitionOpt (V W : Valuation E) (S I J : Finset E) : Prop :=
  Disjoint I J ∧ I ∪ J = S ∧ V.valid I ∧ W.valid J ∧
  ∀ I' J', Disjoint I' J' → I' ∪ J' = S → V.valid I' → W.valid J' →
    V.value I' + W.value J' ≤ V.value I + W.value J

theorem exists_best {X : Type*} [Fintype X] {R : Type*} [LinearOrder R]
    (P : X → Prop) (f : X → R) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  classical
  let S : Finset X := Finset.univ.filter P
  have hs : S.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simp [S, hx]⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S f hs
  refine ⟨x, by simpa [S] using hx, ?_⟩
  intro y hy
  exact hmax y (by simp [S, hy])

theorem exists_global_max [Fintype E] (V : Valuation E) (h : ∃ I, V.valid I) :
    ∃ I, GlobalMax V I := by
  exact exists_best V.valid V.value h

theorem local_to_global [Fintype E] (V : Valuation E) (I : Finset E)
    (hI : LocalMax V I) : GlobalMax V I := by
  classical
  by_contra hNo
  obtain ⟨J0, hJ0⟩ := exists_global_max V ⟨I, hI.1⟩
  obtain ⟨J, hJ, hTie⟩ := exists_best (GlobalMax V) (fun A => (A ∩ I).card)
    ⟨J0, hJ0⟩
  have hneq : I ≠ J := fun he => hNo (he.symm ▸ hJ)
  have hs : ¬ I ⊆ J := fun he =>
    hneq (Finset.eq_of_subset_of_card_le he (V.card_eq I J hI.1 hJ.1).ge)
  have hExists : ∃ x ∈ I, x ∉ J := by
    by_contra h
    apply hs
    intro x hx
    by_contra hxJ
    exact h ⟨x, hx, hxJ⟩
  obtain ⟨x, hxI, hxJ⟩ := hExists
  obtain ⟨y, hy, hImp, hNew, hval⟩ :=
    V.exchange I J hI.1 hJ.1 x (Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩)
  have hy' := Finset.mem_sdiff.mp hy
  have h1 := hI.2 x hxI y hy'.2 hImp
  have h2 := hJ.2 (swap J y x) hNew
  have hEq : V.value (swap J y x) = V.value J := by linarith
  have hMax : GlobalMax V (swap J y x) := ⟨hNew, fun A hA => by rw [hEq]; exact hJ.2 A hA⟩
  have hi : swap J y x ∩ I = insert x (J ∩ I) := by
    ext z
    by_cases hz : z = x
    · subst z
      simp [swap, hxI]
    · simp only [swap, Finset.mem_insert, Finset.mem_inter, Finset.mem_erase]
      simp [hz]
      intro hIz _ he
      exact hy'.2 (he ▸ hIz)
  have hc := hTie (swap J y x) hMax
  rw [hi, Finset.card_insert_of_notMem (by simp [hxJ])] at hc
  omega

end ValuedExchange

#print axioms ValuedExchange.local_to_global
#print axioms ValuedExchange.Valuation.cond
#print axioms ValuedExchange.Valuation.priced
