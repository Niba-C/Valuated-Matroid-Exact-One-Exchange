import ValuedExchange.Allocation

namespace ValuedExchange
universe u
variable {E : Type u} [DecidableEq E]

structure Pool (E : Type u) [DecidableEq E] where
  free : Finset E
  redFixed : Finset E
  blueFixed : Finset E
  free_red : Disjoint free redFixed
  free_blue : Disjoint free blueFixed
  red_blue : Disjoint redFixed blueFixed

namespace Pool

def total (P : Pool E) : Finset E := (P.free ∪ P.redFixed) ∪ P.blueFixed

def red (P : Pool E) (I : Finset E) : Finset E := I ∪ P.redFixed

def blue (P : Pool E) (J : Finset E) : Finset E := J ∪ P.blueFixed

def redVal (P : Pool E) (ω : Valuation E) : Valuation E :=
  ω.cond P.free P.redFixed P.free_red

def blueVal (P : Pool E) (ω : Valuation E) : Valuation E :=
  ω.cond P.free P.blueFixed P.free_blue

@[simp] theorem red_valid (P : Pool E) (ω : Valuation E) (I : Finset E) :
    (P.redVal ω).valid I ↔ I ⊆ P.free ∧ ω.valid (P.red I) := Iff.rfl
@[simp] theorem blue_valid (P : Pool E) (ω : Valuation E) (J : Finset E) :
    (P.blueVal ω).valid J ↔ J ⊆ P.free ∧ ω.valid (P.blue J) := Iff.rfl
@[simp] theorem red_value (P : Pool E) (ω : Valuation E) (I : Finset E) :
    (P.redVal ω).value I = ω.value (P.red I) := rfl
@[simp] theorem blue_value (P : Pool E) (ω : Valuation E) (J : Finset E) :
    (P.blueVal ω).value J = ω.value (P.blue J) := rfl

theorem free_subsets (P : Pool E) {I J : Finset E} (hcover : I ∪ J = P.free) :
    I ⊆ P.free ∧ J ⊆ P.free := by
  rw [← hcover]
  exact ⟨fun x hx => Finset.mem_union.mpr (Or.inl hx), fun x hx => Finset.mem_union.mpr (Or.inr hx)⟩

theorem full_partition (P : Pool E) {I J : Finset E}
    (hdis : Disjoint I J) (hcover : I ∪ J = P.free) :
    Disjoint (P.red I) (P.blue J) ∧ P.red I ∪ P.blue J = P.total := by
  have hsub := P.free_subsets hcover
  constructor
  · unfold red blue
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hdis, Disjoint.mono_left hsub.1 P.free_blue⟩,
      ⟨(Disjoint.mono_left hsub.2 P.free_red).symm, P.red_blue⟩⟩
  · ext x
    simp only [red, blue, total, Finset.mem_union, ← hcover]
    tauto

theorem free_dis_red (P : Pool E) {I : Finset E} (hI : I ⊆ P.free) :
    Disjoint I P.redFixed := Disjoint.mono_left hI P.free_red
theorem free_dis_blue (P : Pool E) {I : Finset E} (hI : I ⊆ P.free) :
    Disjoint I P.blueFixed := Disjoint.mono_left hI P.free_blue

theorem red_swap (P : Pool E) {I : Finset E} {a b : E}
    (ha : a ∈ I) (hI : I ⊆ P.free) :
    P.red (swap I a b) = swap (P.red I) a b := by
  change swap I a b ∪ P.redFixed = swap (I ∪ P.redFixed) a b
  exact (swap_union_fixed (Finset.disjoint_left.mp P.free_red (hI ha))).symm

theorem blue_swap (P : Pool E) {J : Finset E} {a b : E}
    (ha : a ∈ J) (hJ : J ⊆ P.free) :
    P.blue (swap J a b) = swap (P.blue J) a b := by
  change swap J a b ∪ P.blueFixed = swap (J ∪ P.blueFixed) a b
  exact (swap_union_fixed (Finset.disjoint_left.mp P.free_blue (hJ ha))).symm

def promote (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) : Pool E where
  free := insert g P.free
  redFixed := P.redFixed
  blueFixed := P.blueFixed.erase g
  free_red := Finset.disjoint_left.mpr (by
    intro z hz hzR
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.disjoint_left.mp P.red_blue hzR hg
    · exact Finset.disjoint_left.mp P.free_red hz hzR)
  free_blue := Finset.disjoint_left.mpr (by
    intro z hz hzB
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (Finset.mem_erase.mp hzB).1 rfl
    · exact Finset.disjoint_left.mp P.free_blue hz (Finset.mem_of_mem_erase hzB))
  red_blue := Disjoint.mono_right (Finset.erase_subset _ _) P.red_blue

@[simp] theorem promote_free (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) :
    (P.promote g hg).free = insert g P.free := rfl
@[simp] theorem promote_redFixed (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) :
    (P.promote g hg).redFixed = P.redFixed := rfl
@[simp] theorem promote_blueFixed (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) :
    (P.promote g hg).blueFixed = P.blueFixed.erase g := rfl

@[simp] theorem promote_total (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) :
    (P.promote g hg).total = P.total := by
  ext x
  simp only [total, promote_free, promote_redFixed, promote_blueFixed,
    Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases he : x = g
  · subst x
    simp [hg]
  · simp [he]

@[simp] theorem promote_red (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) (I : Finset E) :
    (P.promote g hg).red I = P.red I := rfl

theorem promote_blue_insert (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) (J : Finset E) :
    (P.promote g hg).blue (insert g J) = P.blue J := by
  ext x
  simp only [blue, promote_blueFixed, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  by_cases he : x = g
  · subst x
    simp [hg]
  · simp [he]

theorem promote_partition (P : Pool E) (g : E) (hg : g ∈ P.blueFixed) {I J : Finset E}
    (hD : Disjoint I J) (hcover : I ∪ J = P.free) :
    Disjoint I (insert g J) ∧ I ∪ insert g J = (P.promote g hg).free := by
  have hsub := P.free_subsets hcover
  have hng : g ∉ I := fun h => Finset.disjoint_left.mp P.free_blue (hsub.1 h) hg
  constructor
  · exact Finset.disjoint_left.mpr (by
      intro x hx hxJ
      rcases Finset.mem_insert.mp hxJ with rfl | hxJ
      · exact hng hx
      · exact Finset.disjoint_left.mp hD hx hxJ)
  · rw [promote_free, ← hcover]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

theorem promote_other_partition (P : Pool E) {g : E} (hg : g ∈ P.blueFixed)
    {I J : Finset E} (hD : Disjoint I J) (hcover : I ∪ J = (P.promote g hg).free)
    (hng : g ∉ I) :
    Disjoint I (J.erase g) ∧ I ∪ J.erase g = P.free ∧
      (P.promote g hg).blue J = P.blue (J.erase g) := by
  have hgJ : g ∈ J := by
    have hm : g ∈ I ∪ J := by rw [hcover,promote_free]; simp
    exact (Finset.mem_union.mp hm).resolve_left hng
  have hgf : g ∉ P.free := fun h => Finset.disjoint_left.mp P.free_blue h hg
  refine ⟨Disjoint.mono_right (Finset.erase_subset _ _) hD, ?_, ?_⟩
  · ext x
    have hh : x ∈ I ∨ x ∈ J ↔ x = g ∨ x ∈ P.free := by
      simpa only [Finset.mem_union, Finset.mem_insert, promote_free] using
        (show x ∈ I ∪ J ↔ x ∈ (P.promote g hg).free by rw [hcover])
    simp only [Finset.mem_union, Finset.mem_erase]
    by_cases he : x = g
    · subst x
      simp [hgf,hng]
    · simpa [he] using hh
  · rw [← P.promote_blue_insert g hg (J.erase g), Finset.insert_erase hgJ]

def initial (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : Pool E where
  free := T ∪ F
  redFixed := A \ T
  blueFixed := B \ F
  free_red := Finset.disjoint_left.mpr (by
    intro z hz hzr
    have hr := Finset.mem_sdiff.mp hzr
    rcases Finset.mem_union.mp hz with ht | hf
    · exact hr.2 ht
    · exact Finset.disjoint_left.mp hAB hr.1 (hF hf))
  free_blue := Finset.disjoint_left.mpr (by
    intro z hz hzb
    have hb := Finset.mem_sdiff.mp hzb
    rcases Finset.mem_union.mp hz with ht | hf
    · exact Finset.disjoint_left.mp hAB (hT ht) hb.1
    · exact hb.2 hf)
  red_blue := Disjoint.mono (Finset.sdiff_subset) (Finset.sdiff_subset) hAB

@[simp] theorem initial_free (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : (initial A B T F hAB hT hF).free = T ∪ F := rfl
@[simp] theorem initial_redFixed (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : (initial A B T F hAB hT hF).redFixed = A \ T := rfl
@[simp] theorem initial_blueFixed (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : (initial A B T F hAB hT hF).blueFixed = B \ F := rfl

theorem initial_red (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : (initial A B T F hAB hT hF).red T = A := by
  exact Finset.union_sdiff_of_subset hT

theorem initial_blue (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : (initial A B T F hAB hT hF).blue F = B := by
  exact Finset.union_sdiff_of_subset hF

theorem initial_total (A B T F : Finset E) (hAB : Disjoint A B)
    (hT : T ⊆ A) (hF : F ⊆ B) : (initial A B T F hAB hT hF).total = A ∪ B := by
  calc
    _ = (initial A B T F hAB hT hF).red T ∪
      (initial A B T F hAB hT hF).blue F :=
      ((initial A B T F hAB hT hF).full_partition
        (Disjoint.mono hT hF hAB) rfl).2.symm
    _ = A ∪ B := by rw [initial_red, initial_blue]

end Pool
end ValuedExchange

#print axioms ValuedExchange.Pool.promote_other_partition
#print axioms ValuedExchange.Pool.initial_total
