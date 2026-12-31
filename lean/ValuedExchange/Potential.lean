import ValuedExchange.WalkTrim
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

namespace ValuedExchange.Graph
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- All lists of length at most the given bound. -/
def listsUpTo : ℕ → Finset (List E)
  | 0 => {[]}
  | n + 1 => insert [] ((Finset.univ : Finset E).biUnion
      (fun x => (listsUpTo n).image (List.cons x)))

theorem mem_listsUpTo (n : ℕ) (L : List E) :
    L ∈ listsUpTo (E := E) n ↔ L.length ≤ n := by
  induction n generalizing L with
  | zero => simp [listsUpTo]
  | succ n ih =>
    cases L with
    | nil => simp [listsUpTo]
    | cons x L =>
      have hm : x :: L ∈ listsUpTo (n + 1) ↔ L ∈ listsUpTo n := by
        constructor
        · intro h
          rw [listsUpTo] at h
          rcases Finset.mem_insert.mp h with hnil | h
          · simp at hnil
          obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp h
          obtain ⟨M, hM, he⟩ := Finset.mem_image.mp h
          injection he with hax hML
          simpa only [hML] using hM
        · intro h
          rw [listsUpTo]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨x, Finset.mem_univ _, Finset.mem_image.mpr ⟨L, h, rfl⟩⟩)
      rw [hm, ih]
      simp

theorem nodup_length_le_card {L : List E} (h : L.Nodup) :
    L.length ≤ Fintype.card E := by
  calc
    L.length = L.toFinset.card := (List.toFinset_card_of_nodup h).symm
    _ ≤ Fintype.card E := Finset.card_le_univ _

/-- No positive simple cycle implies a potential making every arc
nonpositive. Longest walks may be replaced by vertex-simple walks. -/
theorem potential_of_noPositive (Arc : E → E → Prop) (w : E → E → ℝ)
    (h : ∀ x L, SimpleCycle Arc x L → walkWeight w x L ≤ 0) :
    ∃ p : E → ℝ, ∀ a b, Arc a b → w a b + p b - p a ≤ 0 := by
  classical
  let W : E → Finset ℝ := fun z =>
    (((Finset.univ : Finset E).product (listsUpTo (E := E) (Fintype.card E))).filter
      (fun q : E × List E => valid Arc q.1 q.2 ∧ finish q.1 q.2 = z)).image
      (fun q => walkWeight w q.1 q.2)
  have hW : ∀ z : E, (W z).Nonempty := by
    intro z
    refine ⟨0, ?_⟩
    dsimp only [W]
    refine Finset.mem_image.mpr ⟨(z, []), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_listsUpTo _ _).mpr
        (by simp)⟩
    · exact ⟨trivial, rfl⟩
  let d : E → ℝ := fun z => (W z).max' (hW z)
  have htop : ∀ z : E, d z ∈ W z := fun z => Finset.max'_mem _ _
  have hbound : ∀ z : E, ∀ q ∈ W z, q ≤ d z := by
    intro z q hq
    exact Finset.le_max' _ _ hq
  refine ⟨fun z => -d z, ?_⟩
  intro a b hab
  obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (htop a)
  obtain ⟨hqmem, hqrel⟩ := Finset.mem_filter.mp hq
  rcases q with ⟨x,L⟩
  change valid Arc x L ∧ finish x L = a at hqrel
  change walkWeight w x L = d a at heq
  have hvl : valid Arc x (L ++ [b]) := (valid_append Arc x L [b]).mpr
    ⟨hqrel.1, by rw [hqrel.2]; exact (valid_singleton Arc a b).mpr hab⟩
  have hfl : finish x (L ++ [b]) = b := finish_append_singleton x L b
  obtain ⟨M, hM, hMf, hMn, hMw⟩ := simplify_walk Arc w h x (L ++ [b]) hvl
  have hlen : M.length ≤ Fintype.card E := by
    have hn := nodup_length_le_card hMn
    simp only [List.length_cons] at hn
    omega
  have hz : walkWeight w x M ∈ W b := by
    dsimp only [W]
    refine Finset.mem_image.mpr ⟨(x, M), ?_, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_listsUpTo _ _).mpr hlen⟩,
        ⟨hM, hMf.trans hfl⟩⟩
  have hle := hbound b _ hz
  rw [walkWeight_append, hqrel.2, weight_singleton, heq] at hMw
  change w a b + -d b - -d a ≤ 0
  linarith

end ValuedExchange.Graph

#print axioms ValuedExchange.Graph.mem_listsUpTo
#print axioms ValuedExchange.Graph.potential_of_noPositive
