import ValuedExchange.Potential

namespace ValuedExchange.Graph
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The finite list of every simple directed cycle, with a specified start. -/
noncomputable def cycles (Arc : E → E → Prop) : Finset (E × List E) := by
  classical
  exact ((Finset.univ : Finset E).product (listsUpTo (E := E) (Fintype.card E))).filter
    (fun q => SimpleCycle Arc q.1 q.2)

theorem mem_cycles (Arc : E → E → Prop) (x : E) (L : List E) :
    (x, L) ∈ cycles Arc ↔ SimpleCycle Arc x L := by
  classical
  simp only [cycles, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_listsUpTo _ _).mpr (nodup_length_le_card h.2.2.2)⟩, h⟩⟩

theorem simpleCycle_length_pos {Arc : E → E → Prop} {x : E} {L : List E}
    (h : SimpleCycle Arc x L) : 0 < L.length := by
  cases L with
  | nil => exact False.elim (h.2.1 rfl)
  | cons y L => simp

/-- Positive cycle yields a positive maximum mean and a potential capped
by that mean, with a shortest cycle all of whose arcs attain the cap. -/
theorem exists_shortest_maxMean (Arc : E → E → Prop) (w : E → E → ℝ)
    (h : ∃ (x : E) (L : List E), SimpleCycle Arc x L ∧ 0 < walkWeight w x L) :
    ∃ (m : ℝ) (p : E → ℝ) (x : E) (L : List E),
      0 < m ∧
      (∀ a b, Arc a b → w a b + p b - p a ≤ m) ∧
      SimpleCycle (fun a b => Arc a b ∧ w a b + p b - p a = m) x L ∧
      (∀ (x' : E) (L' : List E),
        SimpleCycle (fun a b => Arc a b ∧ w a b + p b - p a = m) x' L' →
          L.length ≤ L'.length) := by
  classical
  let means : Finset ℝ := (cycles Arc).image
    (fun q => walkWeight w q.1 q.2 / (q.2.length : ℝ))
  obtain ⟨x0, L0, hC0, hw0⟩ := h
  have hmean0 : walkWeight w x0 L0 / (L0.length : ℝ) ∈ means :=
    Finset.mem_image.mpr ⟨(x0,L0), (mem_cycles Arc x0 L0).mpr hC0, rfl⟩
  have hnon : means.Nonempty := ⟨_, hmean0⟩
  let m := means.max' hnon
  have hm : 0 < m := lt_of_lt_of_le
    (div_pos hw0 (by exact_mod_cast simpleCycle_length_pos hC0))
    (Finset.le_max' _ _ hmean0)
  have hcycleCap : ∀ x L, SimpleCycle Arc x L →
      walkWeight w x L ≤ m * (L.length : ℝ) := by
    intro x L hC
    have hv : walkWeight w x L / (L.length : ℝ) ∈ means :=
      Finset.mem_image.mpr ⟨(x,L), (mem_cycles Arc x L).mpr hC, rfl⟩
    have hpos : (0 : ℝ) < (L.length : ℝ) := by
      exact_mod_cast simpleCycle_length_pos hC
    exact (div_le_iff₀ hpos).mp (show walkWeight w x L / (L.length : ℝ) ≤ m from
      Finset.le_max' _ _ hv)
  let shift : E → E → ℝ := fun a b => w a b - m
  have hshift : ∀ x L, SimpleCycle Arc x L → walkWeight shift x L ≤ 0 := by
    intro x L hC
    have he : walkWeight shift x L = walkWeight w x L - m * (L.length : ℝ) := by
      simpa [shift] using adjusted_weight w (fun _ => 0) m x L
    rw [he]
    exact sub_nonpos.mpr (hcycleCap x L hC)
  obtain ⟨p, hp⟩ := potential_of_noPositive Arc shift hshift
  have hcap : ∀ a b, Arc a b → w a b + p b - p a ≤ m := by
    intro a b hab
    have h := hp a b hab
    dsimp only [shift] at h
    linarith
  have hmem : m ∈ means := Finset.max'_mem _ _
  obtain ⟨q, hqC, hqmean⟩ := Finset.mem_image.mp hmem
  rcases q with ⟨x1,L1⟩
  have hC1 := (mem_cycles Arc x1 L1).mp hqC
  change walkWeight w x1 L1 / (L1.length : ℝ) = m at hqmean
  have hpos : (0 : ℝ) < (L1.length : ℝ) := by
    exact_mod_cast simpleCycle_length_pos hC1
  have hraw : walkWeight w x1 L1 = m * (L1.length : ℝ) :=
    (div_eq_iff (ne_of_gt hpos)).mp hqmean
  let adjW : E → E → ℝ := fun a b => w a b + p b - p a
  let tight : E → E → Prop := fun a b => Arc a b ∧ adjW a b = m
  have headj : walkWeight adjW x1 L1 = m * (L1.length : ℝ) := by
    have he : walkWeight adjW x1 L1 =
        walkWeight w x1 L1 + p (finish x1 L1) - p x1 := by
      simpa [adjW] using adjusted_weight w p 0 x1 L1
    rw [he, hC1.2.2.1, hraw]
    ring
  have hct : SimpleCycle tight x1 L1 :=
    ⟨tight_valid Arc adjW m hcap x1 L1 hC1.1 headj, hC1.2⟩
  let lengths : Finset ℕ := (cycles tight).image (fun q => q.2.length)
  have hctmem : L1.length ∈ lengths := Finset.mem_image.mpr
    ⟨(x1,L1), (mem_cycles tight x1 L1).mpr hct, rfl⟩
  have hlenNon : lengths.Nonempty := ⟨_, hctmem⟩
  have hminMem : lengths.min' hlenNon ∈ lengths := Finset.min'_mem _ _
  obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hminMem
  rcases q with ⟨x,L⟩
  have hC := (mem_cycles tight x L).mp hq
  refine ⟨m, p, x, L, hm, hcap, hC, ?_⟩
  intro x' L' hC'
  have hv : L'.length ∈ lengths := Finset.mem_image.mpr
    ⟨(x',L'), (mem_cycles tight x' L').mpr hC', rfl⟩
  have hl := Finset.min'_le lengths _ hv
  change L.length = lengths.min' hlenNon at hqeq
  rw [hqeq]
  exact hl

end ValuedExchange.Graph

#print axioms ValuedExchange.Graph.mem_cycles
#print axioms ValuedExchange.Graph.exists_shortest_maxMean
