import ValuedExchange.MatchingGain

open scoped BigOperators
namespace ValuedExchange
noncomputable section
variable {E : Type*} [DecidableEq E]

theorem transfer_swap_remove {I U V : Finset E} {u v : E}
    (hU : U ⊆ I) (hV : Disjoint I V) (hu : u ∈ U) (hv : v ∈ V) :
    swap (transfer I U V) v u = transfer I (U.erase u) (V.erase v) := by
  have hui : u ∈ I := hU hu
  have hvi : v ∉ I := fun h => (Finset.disjoint_left.mp hV) h hv
  have huv : u ≠ v := fun h => hvi (h ▸ hui)
  ext z
  by_cases hzu : z = u
  · subst z
    simp [swap, transfer, hui]
  · by_cases hzv : z = v
    · subst z
      simp [swap, transfer, hvi, huv.symm]
    · simp [swap, transfer, hzu, hzv]

private theorem matching_gain_upper_aux (ν : Valuation E) (I : Finset E)
    (hI : ν.valid I) :
    ∀ (n : ℕ) (U V : Finset E), U.card = n → U ⊆ I → Disjoint I V →
    U.card = V.card → ν.valid (transfer I U V) →
    ∃ m : Matching U V, matchingFeasible ν I m ∧
      ν.value (transfer I U V) - ν.value I ≤ matchingGain ν I m := by
  classical
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih U V hn hU hV hc hJ
  by_cases hU0 : U = ∅
  · have hV0 : V = ∅ := Finset.card_eq_zero.mp (by simpa [hU0] using hc.symm)
    subst U
    subst V
    refine ⟨Equiv.refl _, ?_, ?_⟩
    · intro u
      exact False.elim (Finset.notMem_empty _ u.property)
    · simp [transfer, matchingGain]
  · have hVne : V.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hV0
      apply hU0
      exact Finset.card_eq_zero.mp (by simpa [hV0] using hc)
    obtain ⟨v,hv⟩ := hVne
    have hvJ : v ∈ transfer I U V := by simp [transfer,hv]
    have hvI : v ∉ I := fun h => (Finset.disjoint_left.mp hV) h hv
    obtain ⟨u,hu,hJ',hI',hval⟩ :=
      ν.exchange (transfer I U V) I hJ hI v (Finset.mem_sdiff.mpr ⟨hvJ,hvI⟩)
    have huI := (Finset.mem_sdiff.mp hu).1
    have hUn : u ∈ U := by
      by_contra h
      have hmem : u ∈ transfer I U V := by
        simp [transfer,huI,h]
      exact (Finset.mem_sdiff.mp hu).2 hmem
    have hsub : U.erase u ⊆ I :=
      fun _ ha => hU (Finset.mem_of_mem_erase ha)
    have hdis : Disjoint I (V.erase v) :=
      Disjoint.mono_right (fun _ ha => Finset.mem_of_mem_erase ha) hV
    have hcn : (U.erase u).card = (V.erase v).card := by
      rw [Finset.card_erase_of_mem hUn,Finset.card_erase_of_mem hv,hc]
    have hlt : (U.erase u).card < n := by
      rw [Finset.card_erase_of_mem hUn,hn]
      have hp := Finset.card_pos.mpr ⟨u,hUn⟩
      omega
    rw [transfer_swap_remove hU hV hUn hv] at hJ' hval
    obtain ⟨m,hm,hmg⟩ := ih _ hlt _ _ rfl hsub hdis hcn hJ'
    refine ⟨appendMatching hUn hv m,
      matchingFeasible_append ν I hUn hv m hm hI', ?_⟩
    rw [matchingGain_append]
    unfold gain
    linarith

theorem matching_gain_upper (ν : Valuation E) (I U V : Finset E)
    (hI : ν.valid I) (hU : U ⊆ I) (hV : Disjoint I V)
    (hc : U.card = V.card) (hJ : ν.valid (transfer I U V)) :
    ∃ m : Matching U V, matchingFeasible ν I m ∧
      ν.value (transfer I U V) - ν.value I ≤ matchingGain ν I m :=
  matching_gain_upper_aux ν I hI U.card U V rfl hU hV hc hJ

end
end ValuedExchange

#print axioms ValuedExchange.matching_gain_upper
