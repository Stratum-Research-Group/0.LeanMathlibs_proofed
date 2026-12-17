import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UltrametricEstimates
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
open Polynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

def NestedBalls (Ω : Type*) [NormedField Ω] : Prop :=
  ∀ (c : ℕ → Ω) (ρ : ℕ → ℝ), Antitone ρ → (∀ n, ‖c (n + 1) - c n‖ ≤ ρ n) →
    ∃ x, ∀ n, ‖x - c n‖ ≤ ρ n

section
variable {C : Type u} [NormedField C] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [IsAlgClosed Ω] [Algebra C Ω]

def IsImmediate (K : IntermediateField C Ω) : Prop :=
  ∀ z ∈ K, z ≠ 0 → ∃ c : C, ‖z - algebraMap C Ω c‖ < ‖z‖

lemma aeval_mem (K : IntermediateField C Ω) (g : Polynomial K) {m : Ω} (hm : m ∈ K) :
    aeval m g ∈ K := by
  have hmeq : m = algebraMap K Ω ⟨m, hm⟩ := rfl
  rw [hmeq, aeval_algebraMap_apply_eq_algebraMap_eval]
  exact SetLike.coe_mem _

lemma immediate_adjoin (K : IntermediateField C Ω) (hK : IsImmediate K) (y : Ω) (r : ℝ)
    (happrox : ∀ s, r < s → ∃ m ∈ K, ‖y - m‖ < s)
    (hrep : ∀ z ∈ IntermediateField.adjoin K {y}, ∃ g h : Polynomial K,
      (g ≠ 0 → ∀ z' ∈ (g.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      (h ≠ 0 → ∀ z' ∈ (h.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      z = aeval y g / aeval y h) :
    IsImmediate ((IntermediateField.adjoin K {y}).restrictScalars C) := by
  intro z hz hz0
  rw [IntermediateField.mem_restrictScalars] at hz
  obtain ⟨g, h, hg, hh, rfl⟩ := hrep z hz
  have hg0 : g ≠ 0 := by rintro rfl; simp at hz0
  have hh0 : h ≠ 0 := by rintro rfl; simp at hz0
  have e1 : ∀ (p : Polynomial K) (x : Ω), aeval x p = (p.map (algebraMap K Ω)).eval x :=
    fun p x => by rw [aeval_def, eval_map]
  obtain ⟨m, hmK, hm⟩ := immediate_quotient (K : Set Ω) y r happrox _ _ (Polynomial.map_ne_zero hg0)
    (Polynomial.map_ne_zero hh0) (hg hg0) (hh hh0)
  rw [← e1, ← e1, ← e1, ← e1] at hm
  set c0 := aeval m g / aeval m h
  have hc0K : c0 ∈ K := K.div_mem (aeval_mem K g hmK) (aeval_mem K h hmK)
  have hc0 : ‖c0‖ = ‖aeval y g / aeval y h‖ := norm_eq_of_sub_lt hm
  have hc00 : c0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc0; exact hz0 (norm_eq_zero.1 hc0.symm)
  obtain ⟨c, hc⟩ := hK c0 hc0K hc00
  refine ⟨c, ?_⟩
  have hsplit : aeval y g / aeval y h - algebraMap C Ω c =
      (aeval y g / aeval y h - c0) + (c0 - algebraMap C Ω c) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt hm (hc0 ▸ hc))

theorem not_exists_gap (K : IntermediateField C Ω) (hK : IsImmediate K)
    (hmax : ∀ K' : IntermediateField C Ω, IsImmediate K' → K ≤ K' → K' ≤ K) (x : Ω) (r : ℝ)
    (hfar : ∀ m ∈ K, r < ‖x - m‖) (happrox : ∀ s, r < s → ∃ m ∈ K, ‖x - m‖ < s) : False := by
  have hr0 : 0 ≤ r := by
    by_contra hr; push_neg at hr
    obtain ⟨m, -, hm⟩ := happrox (r / 2) (by linarith)
    linarith [norm_nonneg (x - m)]
  have far_y : ∀ y, ‖y - x‖ ≤ r → ∀ m ∈ K, r < ‖y - m‖ := by
    intro y hy m hm
    by_contra hc; push_neg at hc
    exact absurd (sub_le_of_le (by rw [norm_sub_rev]; exact hy) hc) (not_le.2 (hfar m hm))
  have approx_y : ∀ y, ‖y - x‖ ≤ r → ∀ s, r < s → ∃ m ∈ K, ‖y - m‖ < s := by
    intro y hy s hs
    obtain ⟨m, hm, h⟩ := happrox s hs
    refine ⟨m, hm, ?_⟩
    have hsplit : y - m = (y - x) + (x - m) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hy hs) h)
  let P : ℕ → Prop := fun n => ∃ g : Polynomial K, g ≠ 0 ∧ g.natDegree = n ∧
    ∃ y : Ω, ‖y - x‖ ≤ r ∧ aeval y g = 0
  have root_in : ∀ (g : Polynomial K) (y z' : Ω), g ≠ 0 → ‖y - x‖ ≤ r →
      z' ∈ (g.map (algebraMap K Ω)).roots → ‖z' - y‖ ≤ r → P g.natDegree := by
    intro g y z' hg hy hz hz'
    refine ⟨g, hg, rfl, z', sub_le_of_le hz' hy, ?_⟩
    rw [mem_roots_map hg] at hz
    rwa [aeval_def]
  have key : ∃ y, ‖y - x‖ ≤ r ∧ ∀ z ∈ IntermediateField.adjoin K {y}, ∃ g h : Polynomial K,
      (g ≠ 0 → ∀ z' ∈ (g.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      (h ≠ 0 → ∀ z' ∈ (h.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      z = aeval y g / aeval y h := by
    classical
    by_cases hex : ∃ n, P n
    · obtain ⟨g, hg0, hgn, y, hy, hgy⟩ := Nat.find_spec hex
      refine ⟨y, hy, fun z hz => ?_⟩
      obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := y) z).1 hz
      have red : ∀ a : Polynomial K, aeval y (a % g) = aeval y a := by
        intro a
        conv_rhs => rw [← EuclideanDomain.div_add_mod a g]
        simp [hgy]
      have good : ∀ a : Polynomial K, a % g ≠ 0 →
          ∀ z' ∈ ((a % g).map (algebraMap K Ω)).roots, r < ‖z' - y‖ := by
        intro a ha z' hz'
        by_contra hc; push_neg at hc
        have hP := root_in (a % g) y z' ha hy hz' hc
        have h1 := Nat.find_min' hex hP
        have h2 : (a % g).natDegree < g.natDegree :=
          natDegree_lt_natDegree ha (degree_mod_lt a hg0)
        omega
      exact ⟨a % g, b % g, good a, good b, by rw [red, red]⟩
    · refine ⟨x, by simpa using hr0, fun z hz => ?_⟩
      obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := x) z).1 hz
      have good : ∀ a : Polynomial K, a ≠ 0 →
          ∀ z' ∈ (a.map (algebraMap K Ω)).roots, r < ‖z' - x‖ := by
        intro a ha z' hz'
        by_contra hc; push_neg at hc
        exact hex ⟨_, root_in a x z' ha (by simpa using hr0) hz' hc⟩
      exact ⟨a, b, good a, good b, rfl⟩
  obtain ⟨y, hy, hrep⟩ := key
  have hI := immediate_adjoin K hK y r (approx_y y hy) hrep
  have hle : K ≤ (IntermediateField.adjoin K {y}).restrictScalars C := by
    intro m hm
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem _ (⟨m, hm⟩ : K)
  have hyK : y ∈ K := hmax _ hI hle (by
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self K y)
  have hcontra := far_y y hy y hyK
  simp at hcontra
  linarith

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension
