import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleAlgHomExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselizationRestriction
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.StableChartRefinement.ChartTower
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem eval₂Hom_injective_of_isGaussTuple {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr : ∀ i, 0 < r i) :
    Function.Injective (eval₂Hom (L.val : L →+* Ω) b) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  ext d
  have h := (norm_eq_and_le_of_isGaussTuple hG).2 q d
  rw [show eval₂ (L.val : L →+* Ω) b q = 0 from hq, norm_zero] at h
  have hpos : 0 < ‖∏ i, b i ^ d i‖ := by
    rw [norm_prod]
    exact Finset.prod_pos fun i _ => by
      rw [norm_pow, (norm_eq_and_le_of_isGaussTuple hG).1 i]; exact pow_pos (by exact_mod_cast hr i) _
  have h' : ‖((q.coeff d : L) : Ω)‖ * ‖∏ i, b i ^ d i‖ ≤ 0 := h
  have h0 : ‖((q.coeff d : L) : Ω)‖ = 0 := by
    by_contra hne
    have := mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) hpos
    linarith
  rw [MvPolynomial.coeff_zero_apply]
  simpa using h0

def toFieldRange (Q₀ : K →ₐ[k] Ω) : K →ₐ[k] Q₀.fieldRange where
  toFun x := ⟨Q₀ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one Q₀)
  map_mul' x y := Subtype.ext (map_mul Q₀ x y)
  map_zero' := Subtype.ext (map_zero Q₀)
  map_add' x y := Subtype.ext (map_add Q₀ x y)
  commutes' c := Subtype.ext (Q₀.commutes c)

theorem toFieldRange_apply (Q₀ : K →ₐ[k] Ω) (x : K) : ((toFieldRange Q₀ x : Q₀.fieldRange) : Ω) = Q₀ x := rfl

theorem toFieldRange_injective (Q₀ : K →ₐ[k] Ω) : Function.Injective (toFieldRange Q₀) := fun x y h =>
  (Q₀ : K →+* Ω).injective (congrArg Subtype.val h)

theorem toFieldRange_surjective (Q₀ : K →ₐ[k] Ω) : Function.Surjective (toFieldRange Q₀) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  exact ⟨x, rfl⟩

theorem eval₂Hom_injective_of_isGaussTuple_fieldRange (Q₀ : K →ₐ[k] Ω) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) Q₀.fieldRange.val b r) (hr : ∀ i, 0 < r i) :
    Function.Injective (eval₂Hom (Q₀ : K →+* Ω) b) := by
  let f : K →+* Q₀.fieldRange := (toFieldRange Q₀ : K →+* Q₀.fieldRange)
  have hf : Function.Injective f := toFieldRange_injective Q₀
  have e : ∀ q, eval₂Hom (Q₀ : K →+* Ω) b q = eval₂Hom (Q₀.fieldRange.val : Q₀.fieldRange →+* Ω) b (map f q) := by
    intro q
    simp only [coe_eval₂Hom, eval₂_map]
    rfl
  intro q q' h
  rw [e, e] at h
  exact map_injective f hf (eval₂Hom_injective_of_isGaussTuple hG hr h)

theorem isSmall_sup_of_fg (M G : IntermediateField k Ω) (hM : IsSmall M) (hG : G.FG) :
    IsSmall (M ⊔ G : IntermediateField k Ω) := by
  obtain ⟨t, rfl⟩ := hG
  exact hM.sup_adjoin t.finite_toSet

end PushedPoint
end Desingularization.LogResolution.PushedBall
