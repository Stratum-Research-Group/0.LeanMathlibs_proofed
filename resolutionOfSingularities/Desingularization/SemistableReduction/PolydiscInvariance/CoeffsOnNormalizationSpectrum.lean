import Desingularization.SemistableReduction.PolydiscInvariance.DeformationOfScaledExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem preservesCoeffs_and_mapsToUnitMultiple_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hScaledPreservesCoeffs : ScaledDeformationPreservesCoeffs k) {σ : Type} [Finite σ] {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K')
    (τ : SeriesAlgHom k K σ) (τ' : SeriesAlgHom k K' σ) (R : Subalgebra k K) (p h : K) (g : K') (E : Set K') (R' : Subalgebra k K')
    (hV : IsPureTranscendentalExtension i v) (hRpt : IsPoint R) (hτ : IsDeformation τ) (hp : p ∈ R) (hp0 : p ≠ 0) (hh : h ∈ R) (hh0 : h ≠ 0)
    (hk : PreservesCoeffs (rescaleSeries (fun _ => h) τ) (R : Set K)) (hs : MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) p)
    (hcoef : ∀ f d, coeff d (τ' (i f)) = g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f)))
    (hsc : ∀ b, MapsToUnitMultiple ((⊥ : Subalgebra k K') : Set K') τ' (v b)) (hEf : E.Finite) (hvE : Set.range v ⊆ E)
    (hEform : ∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'sp : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))))
    (hg : g ∈ R') : PreservesCoeffs τ' (R' : Set K') ∧ MapsToUnitMultiple (R' : Set K') τ' (i p * ∏ t, v t) := by
  have hpt := hB.pt hR'pt
  exact hScaledPreservesCoeffs i v τ τ' R p h g E R' R' hV hRpt hτ hp hp0 hh hh0 hk hs hcoef hsc hEf hvE hEform hR'pt hR'sp le_rfl
    hpt.2.2.2.1 hpt.2.1 hg (fun f hf => hf)

theorem le_one_and_eq_one_of_isUnit_of_eq_gaussNorm {σ : Type} {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} {R' : Subalgebra k K'} {φ : K' → MvPowerSeries σ K'}
    (hga : ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' (φ f)) (hk : PreservesCoeffs φ (R' : Set K')) (hm : IsDeformation φ) (hcen : η'.HasCenter R') :
    (∀ f ∈ R', η₁'.v f ≤ 1) ∧ (∀ b, Desingularization.LogRegularModels.IsUnitIn R' b → η₁'.v b = 1) := by
  have hle : ∀ f ∈ R', ∀ d, η'.v (coeff d (φ f)) ≤ 1 := fun f hf d => (hcen.2 _ (hk f hf d)).1
  refine ⟨fun f hf => by rw [hga f hf]; exact gaussNorm_le_one η' (hle f hf), fun b hb => ?_⟩
  have h1 := le_gaussNorm η' (hle b hb.1) 0
  rw [coeff_zero_eq_constantCoeff_apply, hm b, ExtendedPresentation.toFun_eq_one_of_isUnitIn hcen hb] at h1
  have h2 := gaussNorm_le_one η' (hle b hb.1)
  rw [hga b hb.1]; linarith

theorem le_ring_of_mem_spec_normalization (hB : SubalgebraSpectrumProperties k) {η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (C₁ : LogCoordinateSystem η₁') {i : K →ₐ[k] K'} {R : Subalgebra k K} {E : Set K'}
    {R' : Subalgebra k K'} (hR'sp : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))))
    (hiR : ∀ f ∈ R, i f ∈ C₁.R) (hE : ∀ e ∈ E, e ∈ C₁.R) (hunit : ∀ b, Desingularization.LogRegularModels.IsUnitIn R' b → η₁'.v b = 1) : R' ≤ C₁.R := by
  have hN : Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E)) ≤ C₁.R := by
    refine normalization_le_of_isNormal hB (Algebra.adjoin_le ?_) (hB.pt C₁.pt).2.1
    rintro _ (⟨f, hf, rfl⟩ | he)
    · exact hiR f hf
    · exact hE _ he
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hR'sp).2.2 x hx
  have hbC := ExtendedPresentation.isUnitIn_of_toFun_eq_one C₁.cen (hN hb) (hunit b hbu)
  rw [div_eq_mul_inv]
  exact C₁.R.mul_mem (hN ha) hbC.2.2

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
