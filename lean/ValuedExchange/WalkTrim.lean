import ValuedExchange.WalkBase

namespace ValuedExchange.Graph

variable {E : Type*}

theorem closed_weight_nonpos (Arc : E → E → Prop) (w : E → E → ℝ)
    (h : ∀ x L, SimpleCycle Arc x L → walkWeight w x L ≤ 0)
    (x : E) (L : List E) (hv : valid Arc x L) (hf : finish x L = x) :
    walkWeight w x L ≤ 0 := by
  classical
  have aux : ∀ n : ℕ, ∀ (x : E) (L : List E), L.length = n →
      valid Arc x L → finish x L = x → walkWeight w x L ≤ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x L hn hv hf
      by_cases hn0 : L = []
      · subst L
        simp [walkWeight]
      by_cases hnd : L.Nodup
      · exact h x L ⟨hv, hn0, hf, hnd⟩
      obtain ⟨a, b, c, y, hsplit⟩ := split_repeat hnd
      let P := a ++ [y]
      let Q := b ++ [y]
      have hL : L = (P ++ Q) ++ c := by
        simpa only [P, Q, List.append_assoc] using hsplit
      subst L
      have hP : finish x P = y := finish_append_singleton x a y
      have hQ : finish (finish x P) Q = finish x P := by
        rw [hP]
        exact finish_append_singleton y b y
      obtain ⟨hvalidQ, hvalidR, hfinish, hweight⟩ :=
        delete_loop Arc w x P Q c hv hQ
      have hsmallQ : Q.length < n := by
        simp [P, Q] at hn ⊢
        omega
      have hsmallR : (P ++ c).length < n := by
        simp [P, Q] at hn ⊢
        omega
      have hQw := ih Q.length hsmallQ (finish x P) Q rfl hvalidQ hQ
      have hRw := ih (P ++ c).length hsmallR x (P ++ c) rfl hvalidR
        (hfinish.symm.trans hf)
      rw [hweight]
      exact add_nonpos hRw hQw
  exact aux L.length x L rfl hv hf

/-- Removing nonpositive closed subwalks gives a vertex-simple walk with
the same endpoints and no smaller weight. -/
theorem simplify_walk (Arc : E → E → Prop) (w : E → E → ℝ)
    (h : ∀ x L, SimpleCycle Arc x L → walkWeight w x L ≤ 0)
    (x : E) (L : List E) (hv : valid Arc x L) :
    ∃ M : List E, valid Arc x M ∧ finish x M = finish x L ∧
      (x :: M).Nodup ∧ walkWeight w x L ≤ walkWeight w x M := by
  classical
  have aux : ∀ n : ℕ, ∀ (x : E) (L : List E), L.length = n →
      valid Arc x L →
      ∃ M : List E, valid Arc x M ∧ finish x M = finish x L ∧
        (x :: M).Nodup ∧ walkWeight w x L ≤ walkWeight w x M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x L hn hv
      by_cases hx : x ∈ L
      · obtain ⟨a, b, hab⟩ := split_mem hx
        let Q := a ++ [x]
        have hL : L = Q ++ b := by simpa [Q, List.append_assoc] using hab
        subst L
        have hf : finish x Q = x := finish_append_singleton x a x
        have hvQ : valid Arc x (Q ++ b) := hL ▸ hv
        obtain ⟨hvalidQ, hvalidB⟩ := (valid_append Arc x Q b).mp hvQ
        rw [hf] at hvalidB
        have hQw := closed_weight_nonpos Arc w h x Q hvalidQ hf
        have hsmall : b.length < n := by simp [Q] at hn; omega
        obtain ⟨M, hM, hMf, hMn, hMw⟩ := ih b.length hsmall x b rfl hvalidB
        refine ⟨M, hM, ?_, hMn, ?_⟩
        · rw [hL]
          rw [finish_append x Q b, hf, hMf]
        · rw [hL]
          rw [walkWeight_append w x Q b, hf]
          linarith
      · by_cases hnd : L.Nodup
        · exact ⟨L, hv, rfl, List.nodup_cons.mpr ⟨hx, hnd⟩, le_rfl⟩
        obtain ⟨a, b, c, y, hsplit⟩ := split_repeat hnd
        let P := a ++ [y]
        let Q := b ++ [y]
        have hL : L = (P ++ Q) ++ c := by
          simpa only [P, Q, List.append_assoc] using hsplit
        subst L
        have hP : finish x P = y := finish_append_singleton x a y
        have hQ : finish (finish x P) Q = finish x P := by
          rw [hP]
          exact finish_append_singleton y b y
        obtain ⟨hvalidQ, hvalidR, hfinish, hweight⟩ :=
          delete_loop Arc w x P Q c hv hQ
        have hQw := closed_weight_nonpos Arc w h (finish x P) Q hvalidQ hQ
        have hsmall : (P ++ c).length < n := by
          simp [P, Q] at hn ⊢
          omega
        obtain ⟨M, hM, hMf, hMn, hMw⟩ :=
          ih (P ++ c).length hsmall x (P ++ c) rfl hvalidR
        refine ⟨M, hM, hMf.trans hfinish.symm, hMn, ?_⟩
        rw [hweight]
        linarith
  exact aux L.length x L rfl hv

theorem walkWeight_le_mean (Arc : E → E → Prop) (w : E → E → ℝ)
    (m : ℝ) (h : ∀ a b, Arc a b → w a b ≤ m) (x : E) (L : List E)
    (hv : valid Arc x L) : walkWeight w x L ≤ m * (L.length : ℝ) := by
  induction L generalizing x with
  | nil => simp [walkWeight]
  | cons y L ih =>
    have hd := h x y hv.1
    have hr := ih y hv.2
    simp only [walkWeight, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem tight_valid (Arc : E → E → Prop) (w : E → E → ℝ)
    (m : ℝ) (h : ∀ a b, Arc a b → w a b ≤ m)
    (x : E) (L : List E) (hv : valid Arc x L)
    (hw : walkWeight w x L = m * (L.length : ℝ)) :
    valid (fun a b => Arc a b ∧ w a b = m) x L := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih =>
    have hd := h x y hv.1
    have hr := walkWeight_le_mean Arc w m h y L hv.2
    simp only [walkWeight, List.length_cons, Nat.cast_add, Nat.cast_one] at hw
    have he : w x y = m := by linarith
    have he' : walkWeight w y L = m * (L.length : ℝ) := by linarith
    exact ⟨⟨hv.1, he⟩, ih y hv.2 he'⟩

end ValuedExchange.Graph

#print axioms ValuedExchange.Graph.closed_weight_nonpos
#print axioms ValuedExchange.Graph.simplify_walk
#print axioms ValuedExchange.Graph.tight_valid
