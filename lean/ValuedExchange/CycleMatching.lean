import ValuedExchange.WalkBase
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace ValuedExchange.Graph

variable {E : Type*} [DecidableEq E]

/-- Rotating a simple directed cycle to any of its vertices preserves the
cycle's vertex multiset, length, and simplicity. -/
theorem rotate_simpleCycle {R : E → E → Prop} {x : E} {L : List E}
    (h : SimpleCycle R x L) {u : E} (hu : u ∈ L) :
    ∃ M : List E, SimpleCycle R u M ∧ M.Perm L := by
  obtain ⟨a, b, hL⟩ := split_mem hu
  have hv : valid R x (a ++ u :: b) := by
    rw [← hL]
    exact h.1
  obtain ⟨ha, hb⟩ := (valid_append R x a (u :: b)).mp hv
  change R (finish x a) u ∧ valid R u b at hb
  have hbf : finish u b = x := by
    have hh := h.2.2.1
    rw [hL, finish_append] at hh
    exact hh
  let M := (b ++ a) ++ [u]
  have hba : valid R u (b ++ a) := by
    apply (valid_append R u b a).mpr
    exact ⟨hb.2, by simpa only [hbf] using ha⟩
  have hbaf : finish u (b ++ a) = finish x a := by
    rw [finish_append, hbf]
  have hPerm : M.Perm L := by
    rw [hL]
    simpa only [M, List.append_assoc, List.singleton_append] using
      (List.perm_append_comm : (b ++ (a ++ [u])).Perm ((a ++ [u]) ++ b))
  refine ⟨M, ⟨?_, ?_, ?_, hPerm.symm.nodup h.2.2.2⟩, hPerm⟩
  · apply (valid_append R u (b ++ a) [u]).mpr
    exact ⟨hba, by simpa only [valid_singleton, hbaf] using hb.1⟩
  · simp [M]
  · exact finish_append_singleton u (b ++ a) u

/-- A shortest simple cycle has exactly one out-neighbor inside the cycle at
every one of its vertices. Any shortcut produces a proper suffix cycle. -/
theorem shortest_cycle_unique_out {R : E → E → Prop} {x : E} {L : List E}
    (h : SimpleCycle R x L)
    (hmin : ∀ z M, SimpleCycle R z M → L.length ≤ M.length)
    {u : E} (hu : u ∈ L) :
    ∃ v ∈ L, R u v ∧ ∀ w ∈ L, R u w → w = v := by
  obtain ⟨M, hM, hp⟩ := rotate_simpleCycle h hu
  cases M with
  | nil => exact (hM.2.1 rfl).elim
  | cons v tail =>
    have hst : R u v ∧ valid R v tail := hM.1
    refine ⟨v, hp.mem_iff.mp (by simp), hst.1, ?_⟩
    intro w hw hwR
    by_contra hne
    have hwM : w ∈ v :: tail := hp.mem_iff.mpr hw
    have hwTail : w ∈ tail := by
      rcases List.mem_cons.mp hwM with he | hm
      · exact (hne he).elim
      · exact hm
    obtain ⟨a, b, htail⟩ := split_mem hwTail
    have htb : valid R v (a ++ w :: b) := by
      rw [← htail]
      exact hst.2
    have hpart := (valid_append R v a (w :: b)).mp htb
    have hve : valid R w b := hpart.2.2
    have hfe : finish w b = u := by
      have hh := hM.2.2.1
      change finish v tail = u at hh
      rw [htail, finish_append] at hh
      exact hh
    have hnd : (w :: b).Nodup := by
      have hn : tail.Nodup := hM.2.2.2.of_cons
      rw [htail] at hn
      exact hn.of_append_right
    have hs : SimpleCycle R u (w :: b) :=
      ⟨⟨hwR, hve⟩, List.cons_ne_nil _ _, hfe, hnd⟩
    have hlarge := hmin u (w :: b) hs
    have hlen := hp.length_eq
    rw [htail] at hlen
    simp only [List.length_cons, List.length_append] at hlen hlarge
    omega

private theorem split_last_aux {L : List E} (h : L ≠ []) :
    ∃ P : List E, ∃ z : E, L = P ++ [z] := by
  induction L with
  | nil => exact (h rfl).elim
  | cons y L ih =>
    by_cases hL : L = []
    · subst L
      exact ⟨[], y, rfl⟩
    · obtain ⟨P, z, hP⟩ := ih hL
      exact ⟨y :: P, z, by simp only [List.cons_append, hP]⟩

private theorem finish_mem_or_eq (x : E) (P : List E) :
    finish x P = x ∨ finish x P ∈ P := by
  induction P generalizing x with
  | nil => exact Or.inl rfl
  | cons y P ih =>
    right
    change finish y P ∈ y :: P
    rcases ih y with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr h)

/-- Every vertex of a directed simple cycle has a predecessor inside it. -/
theorem cycle_has_in {R : E → E → Prop} {x : E} {L : List E}
    (h : SimpleCycle R x L) {u : E} (hu : u ∈ L) :
    ∃ v ∈ L, R v u := by
  obtain ⟨M, hM, hp⟩ := rotate_simpleCycle h hu
  obtain ⟨P, z, hP⟩ := split_last_aux hM.2.1
  have hzu : z = u := by
    have hf := hM.2.2.1
    rw [hP, finish_append_singleton] at hf
    exact hf
  have hv : valid R u (P ++ [z]) := by
    rw [← hP]
    exact hM.1
  have he : R (finish u P) z :=
    (valid_singleton R (finish u P) z).mp ((valid_append R u P [z]).mp hv).2
  refine ⟨finish u P, ?_, by simpa only [hzu] using he⟩
  rcases finish_mem_or_eq u P with heq | hm
  · simpa only [heq] using hu
  · apply hp.mem_iff.mp
    rw [hP]
    exact List.mem_append.mpr (Or.inl hm)

/-- A shortest bipartite directed cycle has a surjective successor function
from either color to the other, and each tight successor is unique. -/
private theorem cycle_side_surj {R : E → E → Prop} {x : E} {L : List E}
    (h : SimpleCycle R x L)
    (hmin : ∀ z M, SimpleCycle R z M → L.length ≤ M.length)
    (I J : Finset E) (hdis : Disjoint I J)
    (hbi : ∀ a b, R a b →
      (a ∈ I ∧ b ∈ J) ∨ (a ∈ J ∧ b ∈ I)) :
    ∃ f : ↥(L.toFinset ∩ I) → ↥(L.toFinset ∩ J),
      Function.Surjective f ∧
      (∀ a, R a.val (f a).val) ∧
      (∀ a b, R a.val b.val → f a = b) := by
  classical
  have hex (a : ↥(L.toFinset ∩ I)) :
      ∃ b : ↥(L.toFinset ∩ J), R a.val b.val ∧
        ∀ c : ↥(L.toFinset ∩ J), R a.val c.val → c = b := by
    have haL := List.mem_toFinset.mp (Finset.mem_inter.mp a.prop).1
    have haI := (Finset.mem_inter.mp a.prop).2
    obtain ⟨b, hbL, hab, huniq⟩ := shortest_cycle_unique_out h hmin haL
    have hbJ : b ∈ J := by
      rcases hbi a.val b hab with h1 | h2
      · exact h1.2
      · exact (Finset.disjoint_left.mp hdis haI h2.1).elim
    refine ⟨⟨b, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbL, hbJ⟩⟩, hab, ?_⟩
    intro c hac
    apply Subtype.ext
    exact huniq c.val (List.mem_toFinset.mp (Finset.mem_inter.mp c.prop).1) hac
  let f : ↥(L.toFinset ∩ I) → ↥(L.toFinset ∩ J) :=
    fun a => Classical.choose (hex a)
  have hf (a) : R a.val (f a).val := (Classical.choose_spec (hex a)).1
  have huniq (a : ↥(L.toFinset ∩ I)) (b : ↥(L.toFinset ∩ J))
      (hab : R a.val b.val) : f a = b :=
    ((Classical.choose_spec (hex a)).2 b hab).symm
  refine ⟨f, ?_, hf, huniq⟩
  intro b
  have hbL := List.mem_toFinset.mp (Finset.mem_inter.mp b.prop).1
  have hbJ := (Finset.mem_inter.mp b.prop).2
  obtain ⟨a, haL, hab⟩ := cycle_has_in h hbL
  have haI : a ∈ I := by
    rcases hbi a b.val hab with h1 | h2
    · exact h1.1
    · exact (Finset.disjoint_left.mp hdis h2.2 hbJ).elim
  let a' : ↥(L.toFinset ∩ I) :=
    ⟨a, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr haL, haI⟩⟩
  exact ⟨a', huniq a' b hab⟩

/-- Unique tight alternating matchings on the original two vertex colors.
The positive total gain follows by price cancellation on these bijections. -/
theorem cycle_matchings {R : E → E → Prop} {x : E} {L : List E}
    (h : SimpleCycle R x L)
    (hmin : ∀ z M, SimpleCycle R z M → L.length ≤ M.length)
    (I J : Finset E) (hdis : Disjoint I J)
    (hbi : ∀ a b, R a b →
      (a ∈ I ∧ b ∈ J) ∨ (a ∈ J ∧ b ∈ I)) :
    ∃ e : ↥(L.toFinset ∩ I) ≃ ↥(L.toFinset ∩ J),
      ∃ f : ↥(L.toFinset ∩ J) ≃ ↥(L.toFinset ∩ I),
        (L.toFinset ∩ I).Nonempty ∧
        (∀ a, R a.val (e a).val) ∧
        (∀ b, R b.val (f b).val) ∧
        (∀ a b, R a.val b.val → e a = b) ∧
        (∀ b a, R b.val a.val → f b = a) := by
  classical
  obtain ⟨e, he, heR, heU⟩ := cycle_side_surj h hmin I J hdis hbi
  obtain ⟨f, hf, hfR, hfU⟩ :=
    cycle_side_surj h hmin J I hdis.symm (fun a b hab => (hbi a b hab).symm)
  have hef : Function.Injective (f ∘ e) :=
    Finite.injective_iff_surjective.mpr (hf.comp he)
  have hfe : Function.Injective (e ∘ f) :=
    Finite.injective_iff_surjective.mpr (he.comp hf)
  have heI : Function.Injective e := fun a b hab =>
    hef (congrArg f hab)
  have hfI : Function.Injective f := fun a b hab =>
    hfe (congrArg e hab)
  have hne : (L.toFinset ∩ I).Nonempty := by
    have hL : L ≠ [] := h.2.1
    obtain ⟨P, z, hz⟩ := split_last_aux hL
    have hzL : z ∈ L := by rw [hz]; simp
    obtain ⟨v, hvL, hzv, _⟩ := shortest_cycle_unique_out h hmin hzL
    rcases hbi z v hzv with h1 | h2
    · exact ⟨z, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzL, h1.1⟩⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvL, h2.2⟩⟩
  exact ⟨Equiv.ofBijective e ⟨heI, he⟩, Equiv.ofBijective f ⟨hfI, hf⟩,
    hne, heR, hfR, heU, hfU⟩

/-- If a matching uses exclusively maximum-price edges, and each tight
out-neighbor in the opposite set is unique, every different feasible matching
has strictly smaller adjusted weight. -/
theorem unique_max_tight_matching {U V : Finset E}
    (w : E → E → ℝ) (μ : ℝ) (Arc : E → E → Prop) (e : ↥U ≃ ↥V)
    (he : ∀ a, w a.val (e a).val = μ)
    (hcap : ∀ a : ↥U, ∀ b : ↥V, Arc a.val b.val → w a.val b.val ≤ μ)
    (huniq : ∀ a : ↥U, ∀ b : ↥V, Arc a.val b.val →
      w a.val b.val = μ → e a = b)
    (e' : ↥U ≃ ↥V) (hne : e' ≠ e)
    (he' : ∀ a, Arc a.val (e' a).val) :
    (∑ a : ↥U, w a.val (e' a).val) < ∑ a : ↥U, w a.val (e a).val := by
  classical
  have hdiff : ∃ a : ↥U, e' a ≠ e a := by
    by_contra hn
    push_neg at hn
    apply hne
    exact Equiv.ext hn
  obtain ⟨a, ha⟩ := hdiff
  apply Finset.sum_lt_sum
  · intro b hb
    rw [he b]
    exact hcap b (e' b) (he' b)
  · refine ⟨a, Finset.mem_univ _, ?_⟩
    rw [he a]
    apply lt_of_le_of_ne (hcap a (e' a) (he' a))
    intro hEq
    exact ha (huniq a (e' a) (he' a) hEq).symm

end ValuedExchange.Graph

#print axioms ValuedExchange.Graph.cycle_matchings
#print axioms ValuedExchange.Graph.unique_max_tight_matching
