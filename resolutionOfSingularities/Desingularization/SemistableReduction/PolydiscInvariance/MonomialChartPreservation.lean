import Desingularization.SemistableReduction.PolydiscInvariance.CoeffsOnNormalizationSpectrum
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem prod_pow_finCast {w : Desingularization.LogRegularModels.SeminormPoint k K'} (C1 : LogCoordinateSystem w) {r : ℕ} (h : r = C1.r) (a : Fin r → ℤ) :
    ∏ i : Fin r, C1.x (Fin.cast h i) ^ a i = ∏ j : Fin C1.r, C1.x j ^ a (Fin.cast h.symm j) := by
  subst h; rfl

theorem isMonomial_of_le {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η') (C1 : LogCoordinateSystem η₁') (hzξ : C.R ≤ C1.R) (hxr : C.r = C1.r)
    (hx : ∀ i, Desingularization.LogRegularModels.IsUnitIn C1.R (C.x i / C1.x (Fin.cast hxr i))) {f : K'} (hf : C.IsMonomial f) : C1.IsMonomial f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun j => a (Fin.cast hxr.symm j), ?_⟩
  have hne : ∀ i, C1.x (Fin.cast hxr i) ≠ 0 := fun i => C1.x_ne _
  have e : f / ∏ j, C1.x j ^ a (Fin.cast hxr.symm j) =
      (f / ∏ i, C.x i ^ a i) * ∏ i, (C.x i / C1.x (Fin.cast hxr i)) ^ a i := by
    rw [← prod_pow_finCast C1 hxr a]
    simp_rw [div_zpow]
    rw [Finset.prod_div_distrib]
    have h1 : ∏ i, C.x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)
    have h2 : ∏ i, C1.x (Fin.cast hxr i) ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hne i)
    field_simp
  rw [e]
  exact ExtendedPresentation.isUnitIn_mul (ExtendedPresentation.isUnitIn_of_le hzξ ha) (ExtendedPresentation.isUnitIn_prod _ _ fun i _ => ExtendedPresentation.isUnitIn_zpow (hx i) _)

theorem exists_isMonomial_div_isUnit {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η') (C1 : LogCoordinateSystem η₁') (hxr : C.r = C1.r)
    (hx : ∀ i, Desingularization.LogRegularModels.IsUnitIn C1.R (C.x i / C1.x (Fin.cast hxr i))) {f : K'} (hf : C1.IsMonomial f) :
    ∃ m, C.IsMonomial m ∧ Desingularization.LogRegularModels.IsUnitIn C1.R (f / m) := by
  obtain ⟨a, ha⟩ := hf
  set b : Fin C.r → ℤ := fun i => a (Fin.cast hxr i)
  have hmon : C.IsMonomial (∏ i, C.x i ^ b i) := by
    refine ⟨b, ?_⟩
    rw [div_self (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i))]
    exact ExtendedPresentation.isUnitIn_one _
  refine ⟨∏ i, C.x i ^ b i, hmon, ?_⟩
  have e : f / ∏ i, C.x i ^ b i = (f / ∏ j, C1.x j ^ a j) * (∏ i, (C.x i / C1.x (Fin.cast hxr i)) ^ b i)⁻¹ := by
    have hb : ∏ j, C1.x j ^ a j = ∏ i : Fin C.r, C1.x (Fin.cast hxr i) ^ b i := by
      rw [prod_pow_finCast C1 hxr b]; simp [b]
    rw [hb]
    simp_rw [div_zpow]
    rw [Finset.prod_div_distrib]
    have h1 : ∏ i, C.x i ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)
    have h2 : ∏ i, C1.x (Fin.cast hxr i) ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C1.x_ne _)
    field_simp
  rw [e]
  exact ExtendedPresentation.isUnitIn_mul ha (ExtendedPresentation.isUnitIn_inv (ExtendedPresentation.isUnitIn_prod _ _ fun i _ => ExtendedPresentation.isUnitIn_zpow (hx i) _))

theorem preservesChart_of_preservesChart_of_le (hB : SubalgebraSpectrumProperties k) (hR : RegularChartLogCoordCorrespondence k) (hKD : PreservesCoeffsDescendsToSpecialization k) {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η') (C1 : LogCoordinateSystem η₁')
    {R' : Subalgebra k K'} {p' : K'} {τs : SeriesAlgHom k K' Unit} (hm : IsDeformation τs) (hR'z : R' ≤ C.R) (hzξ : C.R ≤ C1.R)
    (hp' : p' ∈ C.R) (hp0 : p' ≠ 0) (hsat : ∀ f ∈ C1.R, ∀ n : ℕ, p' ^ n * f ∈ C.R → f ∈ C.R)
    (hcoef : ∀ f ∈ R', ∀ d, ∃ n : ℕ, p' ^ n * coeff d (τs f) ∈ C.R) (hden : C.HasMonomialDenominators R')
    (hmono : ∀ m ∈ C.R, m ∈ Desingularization.LogRegularModels.monomials (principalIdeal p') C.R ↔ C.IsMonomial m) (hxr : C.r = C1.r)
    (hx : ∀ i, Desingularization.LogRegularModels.IsUnitIn C1.R (C.x i / C1.x (Fin.cast hxr i))) (hk1 : C1.PreservesChart τs) : C.PreservesChart τs := by
  have hloc : IsLocalSubalgebra C.R := (hB.pt C.pt).1
  obtain ⟨hkz, hsz⟩ := hKD τs R' C.R C1.R p' hm hloc hR'z hzξ hp' hp0 hsat hcoef
    (fun f hf => by
      obtain ⟨b, hb, hmon, hfb⟩ := hden.2 f hf
      exact ⟨b, hb, (hmono b (hR'z hb)).2 hmon, hfb⟩) hk1.1
    (fun b hb => (hR.mon C1).2.2.2.2 τs hm hk1 b (isMonomial_of_le C C1 hzξ hxr hx ((hmono b hb.1).1 hb)))
  exact ⟨hkz, fun i => hsz (C.x i) ((hmono _ (monomialCoord_mem hR C i)).2 (ExtendedPresentation.isMonomial_monomialCoord C i))⟩

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
