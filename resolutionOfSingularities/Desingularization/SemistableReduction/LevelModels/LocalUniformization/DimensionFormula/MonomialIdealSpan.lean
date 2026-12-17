import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def idealOfSpan (R : Subalgebra vk.integer K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan_iff {R : Subalgebra vk.integer K} {T : Set K} (x : R) : x ∈ idealOfSpan R T ↔ (x : K) ∈ span R T := Iff.rfl

theorem mem_radical_iff_mem_radical_idealOfSpan {R : Subalgebra vk.integer K} {T : Set K} (x : R) : (x : K) ∈ radical R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan_iff]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_idealOfSpan_iff] at hn; simpa using hn⟩

theorem span_subset_radical {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ radical R T) : span R S ⊆ radical R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_radical_iff_mem_radical_idealOfSpan (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_radical_iff_mem_radical_idealOfSpan (T := T) ⟨y, hy.1⟩).1 hy
    have := (mem_radical_iff_mem_radical_idealOfSpan (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using this
  | smul r x _ hx =>
    have hx' := (mem_radical_iff_mem_radical_idealOfSpan (T := T) ⟨x, hx.1⟩).1 hx
    have := (mem_radical_iff_mem_radical_idealOfSpan (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]; simpa using this

theorem radical_singleton_subset_of_le {R R' : Subalgebra vk.integer K} (hle : R ≤ R') {m : K} : radical R {m} ⊆ radical R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  refine ⟨hle hf, n, Submodule.mem_span_singleton.mpr ⟨⟨r, hle r.2⟩, ?_⟩⟩
  rw [← hr]; rfl

theorem monomials_subset_of_le {π : IdealSheaf vk K} {R R' : Subalgebra vk.integer K} (hle : R ≤ R') (hπ : π R' = span R' (π R)) :
    monomials π R ⊆ monomials π R' := by
  rintro m ⟨hm, hm0, hrad⟩
  refine ⟨hle hm, hm0, ?_⟩
  rw [hπ]
  exact span_subset_radical (fun f hf => radical_singleton_subset_of_le hle (hrad hf))

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb
  refine ⟨hfR, a + b, Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩⟩
  rw [pow_add, ← hr, ← hs]
  change ((r : K) * (s : K)) * (m * m') = ((r : K) * m) * ((s : K) * m')
  ring

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals
