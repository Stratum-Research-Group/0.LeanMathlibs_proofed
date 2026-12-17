import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorusExpansionCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_subset (R : Subalgebra vk.integer K) {X : Set K} (hX : X ⊆ R) : span R X ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem mem_span_singleton {R : Subalgebra vk.integer K} {m x : K} : x ∈ span R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_monomials_of_pow_mem_span {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {G m : K} (hπ : π R = span R {G}) (hG : G ∈ R)
    (hm : m ∈ R) (hm0 : m ≠ 0) (n : ℕ) (hn : G ^ n ∈ span R {m}) : m ∈ monomials π R := by
  refine ⟨hm, hm0, fun f hf => ?_⟩
  rw [hπ, mem_span_singleton] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  obtain ⟨s, hs, hs'⟩ := mem_span_singleton.mp hn
  refine ⟨R.mul_mem hr hG, n, mem_span_singleton.mpr ⟨r ^ n * s, R.mul_mem (R.pow_mem hr n) hs, ?_⟩⟩
  rw [mul_pow, hs']
  ring

theorem hasCoeffsIn_expansionOfList_singleton (q : LocalPresentation vk K) (S : Set K) (h0 : (0 : K) ∈ S) (f : K) (hf : HasCoeffsIn S (q.τ f)) :
    HasCoeffsIn S ((expansionOfList [q]).τ f) := by
  have key : ∀ d' : Fin q.N ⊕ Empty →₀ ℕ,
      coeff d' (composeExpansions q.τ (fun f => (C f : MvPowerSeries Empty K)) f) ∈ S := by
    intro d'
    rw [coeff_composeExpansions, MvPowerSeries.coeff_C]
    split_ifs
    · exact hf _
    · rw [map_zero, map_zero]
      exact h0
  exact key

end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_monomials (i : K →ₐ[k] K') {π : IdealSheaf vk K} {π' : IdealSheaf vk K'} {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    {g m : K} (hπ : π R = span R {g}) (hπ' : π' R' = span R' {i g}) (hle : R.map (i.restrictScalars vk.integer) ≤ R') (hg : g ∈ R)
    (hm : m ∈ monomials π R) : i m ∈ monomials π' R' := by
  have hgπ : g ∈ π R := by
    rw [hπ]
    exact Submodule.subset_span rfl
  obtain ⟨-, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨s, hs, hs'⟩ := mem_span_singleton.mp hn
  refine mem_monomials_of_pow_mem_span hπ' (hle ⟨g, hg, rfl⟩) (hle ⟨m, hm.1, rfl⟩) ?_ n
    (mem_span_singleton.mpr ⟨i s, hle ⟨s, hs, rfl⟩, by rw [← map_pow, hs', map_mul]⟩)
  intro h0
  exact hm.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveLiftsToCube
