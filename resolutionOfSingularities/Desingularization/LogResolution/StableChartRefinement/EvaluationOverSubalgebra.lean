import Desingularization.LogResolution.StableChartRefinement.ExtendedPoint
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartInclusions
import Desingularization.HenselianFunctions.TranslationDynamics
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
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω}

theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h1
  have h2 := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact absurd h3 (not_le.2 h)
    · exact h3

def aevalOverSubalgebra (B : Subalgebra k Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) B →ₐ[k] Ω :=
  (MvPolynomial.aeval a).restrictScalars k

def evalAlongAlgHom {B : Subalgebra k Ω} (φ : B →ₐ[k] Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) B →+* Ω :=
  eval₂Hom (φ : B →+* Ω) a

variable {B : Subalgebra k Ω}

theorem aevalOverSubalgebra_apply (p : MvPolynomial (Fin N) B) : aevalOverSubalgebra B a p = eval₂ (B.val : B →+* Ω) a p := rfl

theorem aevalOverSubalgebra_eq_sum (p : MvPolynomial (Fin N) B) :
    aevalOverSubalgebra B a p = ∑ d ∈ p.support, ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i := by
  rw [aevalOverSubalgebra_apply, eval₂_eq]; rfl

theorem evalAlongAlgHom_eq_sum (φ : B →ₐ[k] Ω) (p : MvPolynomial (Fin N) B) :
    evalAlongAlgHom φ a p = ∑ d ∈ p.support, φ (p.coeff d) * ∏ i ∈ d.support, a i ^ d i := by
  rw [evalAlongAlgHom, coe_eval₂Hom, eval₂_eq]; rfl

theorem aevalOverSubalgebra_C (b : B) : aevalOverSubalgebra B a (C b) = b := by rw [aevalOverSubalgebra_apply, eval₂_C]; rfl

theorem aevalOverSubalgebra_X (i : Fin N) : aevalOverSubalgebra B a (X i : MvPolynomial (Fin N) B) = a i := by rw [aevalOverSubalgebra_apply, eval₂_X]

theorem evalAlongAlgHom_C (φ : B →ₐ[k] Ω) (b : B) : evalAlongAlgHom φ a (C b) = φ b := by rw [evalAlongAlgHom, eval₂Hom_C]; rfl

theorem evalAlongAlgHom_X (φ : B →ₐ[k] Ω) (i : Fin N) : evalAlongAlgHom φ a (X i : MvPolynomial (Fin N) B) = a i := by
  rw [evalAlongAlgHom, eval₂Hom_X']

theorem norm_prod_pow_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (d : Fin N →₀ ℕ) : ‖∏ i ∈ d.support, a i ^ d i‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, ha1, one_pow]

theorem norm_coeff_le_norm_aevalOverSubalgebra {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (p : MvPolynomial (Fin N) B) (d : Fin N →₀ ℕ) : ‖((p.coeff d : B) : Ω)‖ ≤ ‖aevalOverSubalgebra B a p‖ := by
  let ι : B →+* L :=
    { toFun := fun b => ⟨b, hBL b b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := hG.2 (p.map ι) d
  rw [coeff_map, eval₂_map] at h
  have e : ((L.val : L →+* Ω).comp ι) = (B.val : B →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  exact h

theorem aevalOverSubalgebra_injective {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    {p q : MvPolynomial (Fin N) B} (h : aevalOverSubalgebra B a p = aevalOverSubalgebra B a q) : p = q := by
  rw [← sub_eq_zero]
  ext d
  have h0 : aevalOverSubalgebra B a (p - q) = 0 := by rw [map_sub, h, sub_self]
  have := norm_coeff_le_norm_aevalOverSubalgebra hBL hG (p - q) d
  rw [h0, norm_zero] at this
  simpa using norm_le_zero_iff.1 this

theorem norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalAlongAlgHom φ a p - aevalOverSubalgebra B a p‖ < 1 := by
  rw [evalAlongAlgHom_eq_sum, aevalOverSubalgebra_eq_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [← sub_mul, norm_mul, norm_prod_pow_eq_one ha1, mul_one]
  exact hφ _

theorem norm_aevalOverSubalgebra_le_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (p : MvPolynomial (Fin N) B) :
    ‖aevalOverSubalgebra B a p‖ ≤ 1 := by
  rw [aevalOverSubalgebra_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one ha1, mul_one]
  exact hB1 _ (p.coeff d).2

theorem exists_aevalOverSubalgebra_eq_of_mem_sup_adjoin {g : Ω} (hg : g ∈ B ⊔ Algebra.adjoin k (Set.range a)) : ∃ p, aevalOverSubalgebra B a p = g := by
  have hle : B ⊔ Algebra.adjoin k (Set.range a) ≤ (aevalOverSubalgebra B a).range := by
    refine sup_le (fun b hb => ⟨C ⟨b, hb⟩, aevalOverSubalgebra_C _⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, aevalOverSubalgebra_X i⟩
  exact hle hg

theorem norm_evalAlongAlgHom_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖aevalOverSubalgebra B a p‖ = 1) : ‖evalAlongAlgHom φ a p‖ = 1 := by
  rw [← h]
  exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 φ hφ p)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
