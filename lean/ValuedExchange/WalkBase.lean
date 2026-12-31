import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ValuedExchange.Graph

variable {E : Type*}

/-- A walk is represented by its start and its successive vertices. -/
def valid (Arc : E → E → Prop) : E → List E → Prop
  | _, [] => True
  | x, y :: L => Arc x y ∧ valid Arc y L

def finish : E → List E → E
  | x, [] => x
  | _, y :: L => finish y L

def walkWeight (w : E → E → ℝ) : E → List E → ℝ
  | _, [] => 0
  | x, y :: L => w x y + walkWeight w y L

/-- The last vertex of the tail is the start; all tail vertices are distinct. -/
def SimpleCycle (Arc : E → E → Prop) (x : E) (L : List E) : Prop :=
  valid Arc x L ∧ L ≠ [] ∧ finish x L = x ∧ L.Nodup

theorem valid_append (Arc : E → E → Prop) (x : E) (L M : List E) :
    valid Arc x (L ++ M) ↔ valid Arc x L ∧ valid Arc (finish x L) M := by
  induction L generalizing x with
  | nil => simp [valid, finish]
  | cons y L ih =>
    simp only [List.cons_append, valid, finish, ih, and_assoc]

theorem finish_append (x : E) (L M : List E) :
    finish x (L ++ M) = finish (finish x L) M := by
  induction L generalizing x with
  | nil => rfl
  | cons y L ih => exact ih y

theorem walkWeight_append (w : E → E → ℝ) (x : E) (L M : List E) :
    walkWeight w x (L ++ M) =
      walkWeight w x L + walkWeight w (finish x L) M := by
  induction L generalizing x with
  | nil => simp [walkWeight, finish]
  | cons y L ih =>
    simp only [List.cons_append, walkWeight, finish, ih, add_assoc]

@[simp] theorem finish_append_singleton (x : E) (L : List E) (y : E) :
    finish x (L ++ [y]) = y := by
  rw [finish_append]
  rfl

@[simp] theorem weight_singleton (w : E → E → ℝ) (x y : E) :
    walkWeight w x [y] = w x y := by simp [walkWeight]

@[simp] theorem valid_singleton (Arc : E → E → Prop) (x y : E) :
    valid Arc x [y] ↔ Arc x y := by simp [valid]

theorem split_mem {y : E} {L : List E} (hy : y ∈ L) :
    ∃ a b : List E, L = a ++ y :: b := by
  induction L with
  | nil => simp at hy
  | cons z L ih =>
    rcases List.mem_cons.mp hy with h | h
    · subst z
      exact ⟨[], L, rfl⟩
    · obtain ⟨a, b, hab⟩ := ih h
      exact ⟨z :: a, b, by simp [hab]⟩

theorem split_repeat {L : List E} (h : ¬ L.Nodup) :
    ∃ a b c : List E, ∃ y : E,
      L = (a ++ [y]) ++ (b ++ [y]) ++ c := by
  classical
  induction L with
  | nil => simp at h
  | cons y L ih =>
    by_cases hy : y ∈ L
    · obtain ⟨b, c, hbc⟩ := split_mem hy
      exact ⟨[], b, c, y, by simp [hbc, List.append_assoc]⟩
    · have hn : ¬ L.Nodup := fun hL => h (List.nodup_cons.mpr ⟨hy, hL⟩)
      obtain ⟨a, b, c, z, habc⟩ := ih hn
      exact ⟨y :: a, b, c, z, by simp [habc, List.append_assoc]⟩

/-- Delete a middle segment returning to the last vertex of the prefix. -/
theorem delete_loop (Arc : E → E → Prop) (w : E → E → ℝ)
    (x : E) (P Q R : List E) (h : valid Arc x ((P ++ Q) ++ R))
    (hQ : finish (finish x P) Q = finish x P) :
    valid Arc (finish x P) Q ∧
    valid Arc x (P ++ R) ∧
    finish x ((P ++ Q) ++ R) = finish x (P ++ R) ∧
    walkWeight w x ((P ++ Q) ++ R) =
      walkWeight w x (P ++ R) + walkWeight w (finish x P) Q := by
  have h1 := (valid_append Arc x (P ++ Q) R).mp h
  have h2 := (valid_append Arc x P Q).mp h1.1
  have hf : finish x (P ++ Q) = finish x P := by
    rw [finish_append, hQ]
  refine ⟨h2.2, (valid_append Arc x P R).mpr ⟨h2.1, ?_⟩, ?_, ?_⟩
  · simpa only [hf] using h1.2
  · simp only [finish_append, hQ]
  · rw [walkWeight_append w x (P ++ Q), walkWeight_append w x P Q,
      walkWeight_append w x P R, hf]
    ring

theorem adjusted_weight (w : E → E → ℝ) (p : E → ℝ) (m : ℝ)
    (x : E) (L : List E) :
    walkWeight (fun a b => w a b + p b - p a - m) x L =
      walkWeight w x L + p (finish x L) - p x - m * (L.length : ℝ) := by
  induction L generalizing x with
  | nil => simp [walkWeight, finish]
  | cons y L ih =>
    simp only [walkWeight, finish, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

theorem nonpos_walk_of_nonpos_edges (Arc : E → E → Prop) (w : E → E → ℝ)
    (h : ∀ a b, Arc a b → w a b ≤ 0) (x : E) (L : List E)
    (hv : valid Arc x L) : walkWeight w x L ≤ 0 := by
  induction L generalizing x with
  | nil => simp [walkWeight]
  | cons y L ih =>
    exact add_nonpos (h x y hv.1) (ih y hv.2)

end ValuedExchange.Graph

#print axioms ValuedExchange.Graph.delete_loop
#print axioms ValuedExchange.Graph.adjusted_weight
#print axioms ValuedExchange.Graph.split_repeat
