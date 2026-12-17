import Desingularization.LogResolution.StableChartRefinement.DominatedChartInclusions
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.LetterIndices
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace LevelZeroAtlas
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {L L' : Type u} [Field L] [Field L'] {F : Type u} [NormedField F]

noncomputable def pullPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e)
    (r : R') : MvPolynomial (Fin e') R →+* MvPolynomial (Fin e) R' :=
  eval₂Hom (C.comp ι) fun i => C r * X (idx i)

theorem evalPoint_comp_pullPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e)
    (r : R') (π : R' →+* F) (t : Fin e → F) :
    (Desingularization.HenselianFunctions.evalPoint π t).comp (pullPolynomial ι idx r) = Desingularization.HenselianFunctions.evalPoint (π.comp ι) fun i => π r * t (idx i) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [pullPolynomial, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp [pullPolynomial, Desingularization.HenselianFunctions.evalPoint]

theorem pullPolynomial_mem_maximalIdealMvPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e) (r : R')
    (v : Valuation L ℝ≥0) (v' : Valuation L' ℝ≥0) (hι : ∀ x : R, v (x : L) < 1 → v' (ι x : L') < 1) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e', pullPolynomial ι idx r x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e := by
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e' ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e).comap (pullPolynomial ι idx r) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    show pullPolynomial ι idx r (C y) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e
    simp only [pullPolynomial, eval₂Hom_C, RingHom.comp_apply]
    exact Ideal.subset_span ⟨ι y, hι y hy, rfl⟩
  exact hle hx

end

section
variable {R : Type u} [CommRing R] [Nontrivial R] {F : Type u} [NormedField F]

theorem exists_common_factor_of_norm_le (π : R →+* F) {e : ℕ} (ν ν₀ : R) (s : Fin e → F)
    (hb : ∀ l, ‖π ν * s l‖ ≤ 1) (hb₀ : ∀ l, ‖π ν₀ * s l‖ ≤ 1)
    (hs₀ : ν₀ ≠ 0 → ‖π ν‖ ≤ ‖π ν₀‖ → ∃ r, r * ν₀ = ν) (hs : ν ≠ 0 → ‖π ν₀‖ ≤ ‖π ν‖ → ∃ r, r * ν = ν₀) :
    ∃ μ r₀ r₁ : R, μ ≠ 0 ∧ r₀ * μ = ν₀ ∧ r₁ * μ = ν ∧ ∃ t : Fin e → F, (∀ l, ‖t l‖ ≤ 1) ∧
      (∀ l, π r₀ * t l = π ν₀ * s l) ∧ ∀ l, π r₁ * t l = π ν * s l := by
  by_cases h0 : ν₀ = 0
  · by_cases h1 : ν = 0
    · refine ⟨1, 0, 0, one_ne_zero, by simp [h0], by simp [h1], 0, fun l => by simp,
        fun l => by simp [h0], fun l => by simp [h1]⟩
    · obtain ⟨r, hr⟩ := hs h1 (by simp [h0])
      refine ⟨ν, r, 1, h1, hr, one_mul _, fun l => π ν * s l, hb, fun l => ?_, fun l => by simp⟩
      rw [← hr, map_mul, mul_assoc]
  · by_cases hle : ‖π ν‖ ≤ ‖π ν₀‖
    · obtain ⟨r, hr⟩ := hs₀ h0 hle
      refine ⟨ν₀, 1, r, h0, one_mul _, hr, fun l => π ν₀ * s l, hb₀, fun l => by simp, fun l => ?_⟩
      rw [← hr, map_mul, mul_assoc]
    · have h1 : ν ≠ 0 := by
        rintro rfl
        simp at hle
      obtain ⟨r, hr⟩ := hs h1 (le_of_lt (not_le.1 hle))
      refine ⟨ν, r, 1, h1, hr, one_mul _, fun l => π ν * s l, hb, fun l => ?_, fun l => by simp⟩
      rw [← hr, map_mul, mul_assoc]

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {κg : Subfield Ω}

section
variable {L : IntermediateField k Ω}

theorem norm_apply_eq_one_of_nnnorm_eq_one {B : Subalgebra k Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : ∀ f : B, ‖π f‖ ≤ 1) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : ‖π ⟨e, hB he⟩‖ = 1 := by
  have hi := C.inv_mem he h1
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at h1
  have hm : (⟨e, hB he⟩ : B) * ⟨e⁻¹, hB hi⟩ = 1 := Subtype.ext (by simp [he0])
  have h := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h2 := hπ ⟨e⁻¹, hB hi⟩
  have h3 := hπ ⟨e, hB he⟩
  nlinarith [norm_nonneg (π ⟨e, hB he⟩), norm_nonneg (π ⟨e⁻¹, hB hi⟩)]

theorem norm_apply_eq_of_isMonomial {B : Subalgebra k Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : IsCentredPoint B C.x π) (f : B) (hf : C.IsMonomial (f : Ω)) : ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, a, hfe⟩ := hf
  let xB : Fin C.r → B := fun i => ⟨C.x i, hB (C.x_mem i).1⟩
  let D : B := ∏ i, xB i ^ (-a i).toNat
  let Nn : B := ⟨e, hB he⟩ * ∏ i, xB i ^ (a i).toNat
  have hx : ∀ i, ‖π (xB i)‖ = ‖C.x i‖ := fun i => (hπ.2 i (xB i) rfl)
  have hDc : (D : Ω) = ∏ i, C.x i ^ (-a i).toNat := by simp [D, xB]
  have hNc : (Nn : Ω) = e * ∏ i, C.x i ^ (a i).toNat := by simp [Nn, xB]
  have he' : ‖e‖ = 1 := by
    rw [← coe_nnnorm, show ‖e‖₊ = 1 from he1]
    rfl
  have hFD : f * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hDc, hNc, hfe, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (C.monomialCoords_ne_zero i)]
    congr 1
    omega
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]
    simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]
    simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx,
      norm_apply_eq_one_of_nnnorm_eq_one hB π (fun g => (hπ.1 g).1) he he1, he']
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [norm_pow]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))
  have h1 : ‖π f‖ * ‖(D : Ω)‖ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π f‖ * ‖(D : Ω)‖ = ‖π f‖ * ‖π D‖ := by rw [hD]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← map_mul, hFD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by rw [← hFD, Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

end

theorem coe_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) (x : centerSubring C) : ((x : K) : Ω) ∈ centerSubalgebraSupAdjoin C a :=
  centerRing_le_centerSubalgebraAdjoin C (show ((x : K) : Ω) ∈ C.R from x.2)

def toAtlasRing (S : ProductChartAtlas κg K a) (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] : centerSubring C →+* S.𝒜.R (S.index C) where
  toFun x := ⟨⟨((x : K) : Ω), mem_adjoinTuple_of_mem_centerSubalgebraAdjoin C _ (coe_mem_centerSubalgebraAdjoin C x)⟩, ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).2 (coe_mem_centerSubalgebraAdjoin C x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_toAtlasRing (S : ProductChartAtlas κg K a) (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] (x : centerSubring C) :
    (((toAtlasRing S C x : S.𝒜.R (S.index C)) : adjoinTuple K a) : Ω) = ((x : K) : Ω) := rfl

end LevelZeroAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower
