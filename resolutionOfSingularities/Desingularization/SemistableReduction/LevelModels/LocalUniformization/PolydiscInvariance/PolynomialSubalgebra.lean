import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem map_mem_mvPowerSeriesCoeffsIn (i : K →ₐ[k] K') {M : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : F ∈ mvPowerSeriesCoeffsIn M σ) :
    MvPowerSeries.map (i : K →+* K') F ∈ mvPowerSeriesCoeffsIn (M.map (i.restrictScalars vk.integer)) σ := fun d => by
  rw [MvPowerSeries.coeff_map]; exact ⟨_, hF d, rfl⟩

theorem map_mem_mvPowerSeriesNonconstCoeffsMul (i : K →ₐ[k] K') {M : Subalgebra vk.integer K} {c : K} {F : MvPowerSeries σ K} (hF : F ∈ mvPowerSeriesNonconstCoeffsMul M c σ) :
    MvPowerSeries.map (i : K →+* K') F ∈ mvPowerSeriesNonconstCoeffsMul (M.map (i.restrictScalars vk.integer)) (i c) σ := by
  refine ⟨map_mem_mvPowerSeriesCoeffsIn i hF.1, fun d hd => ?_⟩
  obtain ⟨m, hm, hme⟩ := hF.2 d hd
  rw [MvPowerSeries.coeff_map, hme]
  exact ⟨i m, ⟨m, hm, rfl⟩, by simp⟩

theorem mvPowerSeriesNonconstCoeffsMul_mono {M M' : Subalgebra vk.integer K'} (h : M ≤ M') {c : K'} : mvPowerSeriesNonconstCoeffsMul M c σ ≤ mvPowerSeriesNonconstCoeffsMul M' c σ :=
  fun _ hF => ⟨fun d => h (hF.1 d), fun d hd => by
    obtain ⟨m, hm, hme⟩ := hF.2 d hd; exact ⟨m, h hm, hme⟩⟩

theorem rescale_mem_mvPowerSeriesNonconstCoeffsMul_of_mem {M : Subalgebra vk.integer K'} {F : MvPowerSeries σ K'} (hF : F ∈ mvPowerSeriesCoeffsIn M σ) {t : K'} (ht : t ∈ M) :
    rescale (fun _ => t) F ∈ mvPowerSeriesNonconstCoeffsMul M t σ := by
  have h1 : F ∈ mvPowerSeriesNonconstCoeffsMul M 1 σ := ⟨hF, fun d _ => ⟨_, hF d, by ring⟩⟩
  have := rescale_mem_mvPowerSeriesNonconstCoeffsMul ht h1
  rwa [one_mul] at this

def polynomialSubalgebra (K' : Type u) [Field K'] [Algebra k K'] (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ K') where
  carrier := {F | ∃ p : MvPolynomial σ K', (p : MvPowerSeries σ K') = F}
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩; exact ⟨p * r, MvPolynomial.coe_mul _ _⟩
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩; exact ⟨p + r, MvPolynomial.coe_add _ _⟩
  algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap vk.integer K' c), by
    rw [MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply]⟩

theorem polynomialSubalgebra_le_polynomials (S : Subalgebra vk.integer K') : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ ≤ polynomialSubalgebra (vk := vk) K' σ := by
  apply Algebra.adjoin_le
  rintro _ (⟨s, -, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨MvPolynomial.C s, MvPolynomial.coe_C _⟩
  · exact ⟨MvPolynomial.X j, MvPolynomial.coe_X _⟩

theorem C_mem_polynomialSubalgebra {S : Subalgebra vk.integer K'} {s : K'} (hs : s ∈ S) : (C s : MvPowerSeries σ K') ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)

theorem X_mem_polynomialSubalgebra (S : Subalgebra vk.integer K') (j : σ) : (X j : MvPowerSeries σ K') ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem mem_polynomialSubalgebra_of_coeff_mem {S : Subalgebra vk.integer K'} {F : MvPowerSeries σ K'} (hP : F ∈ polynomialSubalgebra (vk := vk) K' σ)
    (hS : ∀ d, coeff d F ∈ S) : F ∈ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.polynomialSubalgebra S σ := by
  classical
  obtain ⟨p, rfl⟩ := hP
  rw [p.as_sum]
  rw [show ((∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) : MvPolynomial σ K') : MvPowerSeries σ K') =
      ∑ d ∈ p.support, ((MvPolynomial.monomial d (p.coeff d) : MvPolynomial σ K') : MvPowerSeries σ K') from
    map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := K')) _ _]
  apply Subalgebra.sum_mem
  intro d _
  rw [MvPolynomial.coe_monomial, MvPowerSeries.monomial_eq']
  apply Subalgebra.mul_mem _ (C_mem_polynomialSubalgebra ?_)
  · exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (X_mem_polynomialSubalgebra S j) _
  · have := hS d
    rwa [MvPolynomial.coeff_coe] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
