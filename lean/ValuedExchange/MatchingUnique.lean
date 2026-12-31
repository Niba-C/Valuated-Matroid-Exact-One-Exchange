import ValuedExchange.MatchingUpper

open scoped BigOperators
namespace ValuedExchange
noncomputable section
variable {E : Type*} [DecidableEq E]

private theorem swap_swap_cancel {I : Finset E} {u v : E}
    (hu : u ∈ I) (hv : v ∉ I) :
    swap (swap I u v) v u = I := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  ext z
  by_cases hzu : z = u
  · subst z
    simp [swap,hu]
  · by_cases hzv : z = v
    · subst z
      simp [swap,hv,huv.symm]
    · simp [swap,hzu,hzv]

private theorem transfer_swap_restore {I U V : Finset E} {u v : E}
    (hU : U ⊆ I) (hV : Disjoint I V) (hu : u ∈ U) (hv : v ∈ V) :
    swap (transfer I (U.erase u) (V.erase v)) u v = transfer I U V := by
  have huV : u ∉ V := (Finset.disjoint_left.mp hV) (hU hu)
  have hvJ : v ∈ transfer I U V := by simp [transfer,hv]
  have huJ : u ∉ transfer I U V := by simp [transfer,hu,huV]
  rw [← transfer_swap_remove hU hV hu hv, swap_swap_cancel hvJ huJ]

private theorem swap_swap_replace {I : Finset E} {u v w : E}
    (hv : v ∉ I) :
    swap (swap I u v) v w = swap I u w := by
  ext z
  by_cases hzw : z = w
  · subst z
    simp [swap]
  · by_cases hzv : z = v
    · subst z
      simp [swap,hv,hzw]
    · simp [swap,hzw,hzv]

private theorem transfer_swap_other {I U V : Finset E} {u v w : E}
    (hV : Disjoint I V) (hv : v ∈ V) (hw : w ∈ V.erase v) :
    swap (transfer I (U.erase u) (V.erase v)) w v =
      transfer I (U.erase u) (V.erase w) := by
  have hwp := Finset.mem_erase.mp hw
  have hwi : w ∉ I := fun h => (Finset.disjoint_left.mp hV) h hwp.2
  ext z
  by_cases hzv : z = v
  · subst z
    simp [swap,transfer,hv,hwp.1.symm]
  · by_cases hzw : z = w
    · subst z
      simp [swap,transfer,hwi,hwp.1]
    · simp [swap,transfer,hzv,hzw]

private theorem unique_max_matching_exchange_aux (ν : Valuation E) (I : Finset E)
    (hI : ν.valid I) :
    ∀ (n : ℕ) (U V : Finset E), U.card = n → U ⊆ I → Disjoint I V →
      ∀ m : Matching U V, uniqueMaxMatching ν I m →
        ν.valid (transfer I U V) ∧
        ν.value (transfer I U V) - ν.value I = matchingGain ν I m := by
  classical
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih U V hn hU hV m hm
  have hc : U.card = V.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr m
  by_cases hU0 : U = ∅
  · have hV0 : V = ∅ := Finset.card_eq_zero.mp (by simpa [hU0] using hc.symm)
    subst U
    subst V
    exact ⟨by simpa [transfer] using hI, by simp [transfer,matchingGain]⟩
  · obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
    let u0 : ↥U := ⟨u,hu⟩
    let v := (m u0).val
    have hv : v ∈ V := (m u0).property
    have huI : u ∈ I := hU hu
    have hvI : v ∉ I := fun h => (Finset.disjoint_left.mp hV) h hv
    have huv : u ≠ v := fun h => hvI (h ▸ huI)
    have hsub : U.erase u ⊆ I :=
      fun _ ha => hU (Finset.mem_of_mem_erase ha)
    have hdis : Disjoint I (V.erase v) :=
      Disjoint.mono_right (fun _ ha => Finset.mem_of_mem_erase ha) hV
    have hlt : (U.erase u).card < n := by
      rw [Finset.card_erase_of_mem hu,hn]
      have hp := Finset.card_pos.mpr ⟨u,hu⟩
      omega
    obtain ⟨hJ',hJgain⟩ := ih _ hlt _ _ rfl hsub hdis
      (removeMatching m u0) (uniqueMaxMatching_remove ν I m u0 hm)
    have hI' : ν.valid (swap I u v) := hm.1 u0
    have hvI' : v ∈ swap I u v := by simp [swap]
    have hvJ' : v ∉ transfer I (U.erase u) (V.erase v) := by
      simp [transfer,hvI]
    obtain ⟨w,hwDiff,hI'',hJ'',hval⟩ :=
      ν.exchange (swap I u v) (transfer I (U.erase u) (V.erase v))
        hI' hJ' v (Finset.mem_sdiff.mpr ⟨hvI',hvJ'⟩)
    have hwChoice : w = u ∨ w ∈ V.erase v := by
      have hwp := Finset.mem_sdiff.mp hwDiff
      rcases Finset.mem_union.mp hwp.1 with ha | ha
      · left
        have hwI := (Finset.mem_sdiff.mp ha).1
        by_contra hne
        have hmem : w ∈ swap I u v := by simp [swap,hne,hwI]
        exact hwp.2 hmem
      · exact Or.inr ha
    have hsum : matchingGain ν I m = matchingGain ν I (removeMatching m u0) +
        gain ν I u v := matchingGain_remove ν I m u0
    rcases hwChoice with rfl | hw
    · rw [swap_swap_cancel huI hvI, transfer_swap_restore hU hV hu hv] at hval
      rw [transfer_swap_restore hU hV hu hv] at hJ''
      have hge : matchingGain ν I m ≤ ν.value (transfer I U V) - ν.value I := by
        rw [hsum]
        unfold gain
        linarith
      obtain ⟨m',hm',hmg⟩ := matching_gain_upper ν I U V hI hU hV hc hJ''
      have hle : matchingGain ν I m' ≤ matchingGain ν I m := by
        by_cases h : m' = m
        · rw [h]
        · exact (hm.2 m' hm' h).le
      exact ⟨hJ'', (hmg.trans hle).antisymm hge⟩
    · have hwp := Finset.mem_erase.mp hw
      rw [swap_swap_replace hvI, transfer_swap_other hV hv hw] at hval
      rw [swap_swap_replace hvI] at hI''
      rw [transfer_swap_other hV hv hw] at hJ''
      have hcw : (U.erase u).card = (V.erase w).card := by
        rw [Finset.card_erase_of_mem hu,Finset.card_erase_of_mem hwp.2,hc]
      obtain ⟨m',hm',hmg⟩ := matching_gain_upper ν I (U.erase u) (V.erase w)
        hI hsub (Disjoint.mono_right (fun _ ha => Finset.mem_of_mem_erase ha) hV)
        hcw hJ''
      let mAlt := appendMatching hu hwp.2 m'
      have hfeas : matchingFeasible ν I mAlt :=
        matchingFeasible_append ν I hu hwp.2 m' hm' hI''
      have hne : mAlt ≠ m := by
        intro he
        have he' := congrArg (fun q : Matching U V => (q u0).val) he
        change (appendMatching hu hwp.2 m' ⟨u,hu⟩).val = v at he'
        rw [appendMatching_at] at he'
        exact hwp.1 he'
      have hlt' := hm.2 mAlt hfeas hne
      change matchingGain ν I (appendMatching hu hwp.2 m') < matchingGain ν I m at hlt'
      rw [matchingGain_append, hsum] at hlt'
      unfold gain at hlt'
      exfalso
      linarith

theorem unique_max_matching_exchange (ν : Valuation E) (I U V : Finset E)
    (hI : ν.valid I) (hU : U ⊆ I) (hV : Disjoint I V)
    (m : Matching U V) (hm : uniqueMaxMatching ν I m) :
    ν.valid (transfer I U V) ∧
      ν.value (transfer I U V) - ν.value I = matchingGain ν I m :=
  unique_max_matching_exchange_aux ν I hI U.card U V rfl hU hV m hm

end
end ValuedExchange

#print axioms ValuedExchange.unique_max_matching_exchange
