import ValuedExchange.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace ValuedExchange
noncomputable section
variable {E : Type*} [DecidableEq E]

abbrev Matching (U V : Finset E) := ↥U ≃ ↥V

def matchingFeasible (ν : Valuation E) (I : Finset E) {U V : Finset E}
    (m : Matching U V) : Prop :=
  ∀ u : ↥U, ν.valid (swap I u.val (m u).val)

def matchingGain (ν : Valuation E) (I : Finset E) {U V : Finset E}
    (m : Matching U V) : ℝ :=
  ∑ u : ↥U, gain ν I u.val (m u).val

def liftErase {U : Finset E} {u : E} (z : ↥(U.erase u)) : ↥U :=
  ⟨z.val, (Finset.mem_erase.mp z.property).2⟩

def toErase {U : Finset E} {u : E} (z : ↥U) (h : z.val ≠ u) :
    ↥(U.erase u) :=
  ⟨z.val, Finset.mem_erase.mpr ⟨h, z.property⟩⟩

private def appendForward {U V : Finset E} {u v : E}
    (hv : v ∈ V) (m : Matching (U.erase u) (V.erase v)) (z : ↥U) : ↥V :=
  if h : z.val = u then ⟨v, hv⟩ else liftErase (m (toErase z h))

private def appendBackward {U V : Finset E} {u v : E}
    (hu : u ∈ U) (m : Matching (U.erase u) (V.erase v)) (z : ↥V) : ↥U :=
  if h : z.val = v then ⟨u, hu⟩ else liftErase (m.symm (toErase z h))

def appendMatching {U V : Finset E} {u v : E} (hu : u ∈ U) (hv : v ∈ V)
    (m : Matching (U.erase u) (V.erase v)) : Matching U V where
  toFun := appendForward hv m
  invFun := appendBackward hu m
  left_inv := by
    intro z
    by_cases hz : z.val = u
    · apply Subtype.ext
      simp [appendForward, appendBackward, hz]
    · let z' : ↥(U.erase u) := toErase z hz
      have hne : (liftErase (m z')).val ≠ v := (Finset.mem_erase.mp (m z').property).1
      have hto : toErase (liftErase (m z')) hne = m z' := by
        apply Subtype.ext
        rfl
      change appendBackward hu m (appendForward hv m z) = z
      simp only [appendForward, dite_eq_right hz]
      change appendBackward hu m (liftErase (m z')) = z
      unfold appendBackward
      rw [dite_eq_right hne, hto, m.symm_apply_apply]
      apply Subtype.ext
      rfl
  right_inv := by
    intro z
    by_cases hz : z.val = v
    · apply Subtype.ext
      simp [appendForward, appendBackward, hz]
    · let z' : ↥(V.erase v) := toErase z hz
      have hne : (liftErase (m.symm z')).val ≠ u := (Finset.mem_erase.mp (m.symm z').property).1
      have hto : toErase (liftErase (m.symm z')) hne = m.symm z' := by
        apply Subtype.ext
        rfl
      change appendForward hv m (appendBackward hu m z) = z
      simp only [appendBackward, dite_eq_right hz]
      change appendForward hv m (liftErase (m.symm z')) = z
      unfold appendForward
      rw [dite_eq_right hne, hto, m.apply_symm_apply]
      apply Subtype.ext
      rfl

@[simp] theorem appendMatching_at {U V : Finset E} {u v : E}
    (hu : u ∈ U) (hv : v ∈ V) (m : Matching (U.erase u) (V.erase v)) :
    appendMatching hu hv m ⟨u, hu⟩ = ⟨v, hv⟩ := by
  change appendForward hv m ⟨u, hu⟩ = ⟨v, hv⟩
  simp [appendForward]

theorem appendMatching_other {U V : Finset E} {u v : E}
    (hu : u ∈ U) (hv : v ∈ V) (m : Matching (U.erase u) (V.erase v))
    (z : ↥(U.erase u)) :
    (appendMatching hu hv m (liftErase z)).val = (m z).val := by
  have hz : (liftErase z).val ≠ u := (Finset.mem_erase.mp z.property).1
  have he : toErase (liftErase z) hz = z := by
    apply Subtype.ext
    rfl
  change (appendForward hv m (liftErase z)).val = _
  unfold appendForward
  rw [dite_eq_right hz, he]
  rfl

def removeMatching {U V : Finset E} (m : Matching U V) (u : ↥U) :
    Matching (U.erase u.val) (V.erase (m u).val) where
  toFun z := ⟨(m (liftErase z)).val, by
    apply Finset.mem_erase.mpr
    refine ⟨?_, (m (liftErase z)).property⟩
    intro h
    have h' : m (liftErase z) = m u := Subtype.ext h
    exact (Finset.mem_erase.mp z.property).1
      (congrArg Subtype.val (m.injective h'))⟩
  invFun z := ⟨(m.symm (liftErase z)).val, by
    apply Finset.mem_erase.mpr
    refine ⟨?_, (m.symm (liftErase z)).property⟩
    intro h
    have h' : m.symm (liftErase z) = u := Subtype.ext h
    have he : liftErase z = m u := by
      calc
        liftErase z = m (m.symm (liftErase z)) := (m.apply_symm_apply _).symm
        _ = m u := congrArg m h'
    exact (Finset.mem_erase.mp z.property).1 (congrArg Subtype.val he)⟩
  left_inv z := by
    apply Subtype.ext
    have he : (⟨(m (liftErase z)).val, (m (liftErase z)).property⟩ : ↥V)
        = m (liftErase z) := by
      apply Subtype.ext
      rfl
    change (m.symm ⟨(m (liftErase z)).val, _⟩).val = z.val
    simpa only [he, m.symm_apply_apply] using
      (show (liftErase z).val = z.val from rfl)
  right_inv z := by
    apply Subtype.ext
    have he : (⟨(m.symm (liftErase z)).val, (m.symm (liftErase z)).property⟩ : ↥U)
        = m.symm (liftErase z) := by
      apply Subtype.ext
      rfl
    change (m ⟨(m.symm (liftErase z)).val, _⟩).val = z.val
    simpa only [he, m.apply_symm_apply] using
      (show (liftErase z).val = z.val from rfl)

@[simp] theorem removeMatching_value {U V : Finset E} (m : Matching U V) (u : ↥U)
    (z : ↥(U.erase u.val)) :
    (removeMatching m u z).val = (m (liftErase z)).val := rfl

theorem append_remove {U V : Finset E} (m : Matching U V) (u : ↥U) :
    appendMatching u.property (m u).property (removeMatching m u) = m := by
  apply Equiv.ext
  intro z
  by_cases h : z.val = u.val
  · have he : z = u := Subtype.ext h
    subst z
    exact appendMatching_at _ _ _
  · let z' : ↥(U.erase u.val) := toErase z h
    have he : liftErase z' = z := by
      apply Subtype.ext
      rfl
    apply Subtype.ext
    rw [← he, appendMatching_other, removeMatching_value]

theorem matchingFeasible_remove (ν : Valuation E) (I : Finset E) {U V : Finset E}
    (m : Matching U V) (hm : matchingFeasible ν I m) (u : ↥U) :
    matchingFeasible ν I (removeMatching m u) := by
  intro z
  exact hm (liftErase z)

theorem matchingFeasible_append (ν : Valuation E) (I : Finset E)
    {U V : Finset E} {u v : E} (hu : u ∈ U) (hv : v ∈ V)
    (m : Matching (U.erase u) (V.erase v))
    (hm : matchingFeasible ν I m) (he : ν.valid (swap I u v)) :
    matchingFeasible ν I (appendMatching hu hv m) := by
  intro z
  by_cases h : z.val = u
  · have heq : z = ⟨u, hu⟩ := Subtype.ext h
    subst z
    simpa only [appendMatching_at] using he
  · let z' : ↥(U.erase u) := toErase z h
    have heq : liftErase z' = z := by
      apply Subtype.ext
      rfl
    rw [← heq, appendMatching_other]
    exact hm z'

end
end ValuedExchange

#print axioms ValuedExchange.appendMatching
#print axioms ValuedExchange.removeMatching
#print axioms ValuedExchange.append_remove
#print axioms ValuedExchange.matchingFeasible_append
