import Desingularization.LogResolution.StableChartRefinement.ExtendedSecondChartPoint
import Desingularization.LogResolution.StableChartRefinement.PointMapIsometryInvariance
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def secondChartRingHom (Y : PushedValuationWithFamilies X) : centerSubring X.C₂ →+* Ω :=
  (Y.Q : adjoinTuple K ![Y.u] →+* Ω).comp
    (((IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u])) : K →+* adjoinTuple K ![Y.u]).comp (centerSubring X.C₂).subtype)

theorem secondChartRingHom_apply (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₂) :
    secondChartRingHom Y b = Y.Q ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩ := rfl

theorem secondChart_centerRing_le_centerSubalgebraAdjoin (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ centerSubalgebraSupAdjoin X.C₂ a := le_trans le_sup_left (le_centerSubalgebra _)

theorem restrictToCenterSubring_extendedSecondChartPoint_apply [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (j : Ω ≃ₐ[k] Ω) (b : centerSubring X.C₂) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val)) b = j (secondChartRingHom Y b) := by
  have hb : ((b : K) : Ω) ∈ X.C₂.R := b.2
  have hS : ((b : K) : Ω) ∈ secondChartAdjoin X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hb
  show extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ _ ⟨((b : K) : Ω), _⟩ = _
  rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ _ _ hS, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin _ _ hb]
  show j (Z.Qb ⟨((b : K) : Ω), _⟩) = _
  rw [secondChartRingHom_apply, Z.Qb_Q ⟨((b : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2⟩ _ rfl]

theorem restrictToCenterSubring_extendedSecondChartPoint_eq_comp [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (j : Ω ≃ₐ[k] Ω) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val)) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y) :=
  RingHom.ext fun b => restrictToCenterSubring_extendedSecondChartPoint_apply hB Z hGaussTupleAdjoin hGQ j b

theorem letterMove_eq_secondPointMap_secondChartRingHom [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (Q : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) Q) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ)
    (b : centerSubring X.C₁) :
    X.mΘ true c Q.1 ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y))
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (secondChartRingHom Y)) X.ν₂ * c i) b := by
  set π := (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val
  have hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π := isCentredPoint_comp_of_isometry hB Y Z.R₁ j hj
  have e := eq_extendedSecondChartPoint_comp_of_liesUnder hB Z hGaussTupleAdjoin hGQ π Q.1 ho.1
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) _ (isCentredPoint_extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π hπ)).1 true c hc
  rw [restrictToCenterSubring_extendedSecondChartPoint_eq_comp hB Z hGaussTupleAdjoin hGQ j] at hm
  rw [← hm, e]
  rfl

theorem secondChartRingHom_eq_extendedPoint (Z : GaussExtension Y) (r : centerSubring X.C₂) :
    secondChartRingHom Y r = Z.Qb ⟨((r : K) : Ω), mem_adjoinTuple_of_mem_secondChart Z _ r.2⟩ := by
  rw [secondChartRingHom_apply, Z.Qb_Q ⟨((r : K) : Ω), (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (r : K).2⟩ _ rfl]

theorem secondChartRingHom_mem_fieldRange (Z : GaussExtension Y) (r : centerSubring X.C₂) : secondChartRingHom Y r ∈ Z.Qb.fieldRange :=
  ⟨_, (secondChartRingHom_eq_extendedPoint Z r).symm⟩

theorem isAdmissible_evalPoint_secondChartRingHom (Z : GaussExtension Y) (t : Fin X.e → Ω) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) (Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) t) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) (secondChartRingHom Y) (fun r => ⟨?_, fun hr => ?_⟩) t ht
  · rw [secondChartRingHom_eq_extendedPoint Z r]
    have := MonomialElements.nnnorm_le_one_of_mem_centerRing Z.R₁ (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X r.2))
    exact_mod_cast this
  · rw [secondChartRingHom_eq_extendedPoint Z r]
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : normValuation Ω ((r : K) : Ω) < 1 := hr
      rw [normValuation_apply] at this; exact_mod_cast this
    exact norm_extendedPoint_lt_one Z (centerRing_secondChart_le_thirdChart X r.2) hr'

theorem thirdChart_isMonomial_secondScale (X : ChartTower p K a FF ℓA) : X.C₃.IsMonomial ((X.ν₂ : K) : Ω) :=
  MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (X.h₂ true).mono

theorem norm_secondChartRingHom_secondScale [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) : ‖secondChartRingHom Y X.ν₂‖ = ‖((X.ν₂ : K) : Ω)‖ := by
  rw [secondChartRingHom_apply]
  have h3 : ((X.ν₂ : K) : Ω) ∈ X.C₃.R := centerRing_secondChart_le_thirdChart X X.ν₂.2
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨X.ν₂.1, h3⟩ : centerSubring X.C₃) (thirdChart_isMonomial_secondScale X) _ rfl

theorem norm_familyParams_eq_one (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖Y.c i‖ = 1 := by
  have h := Y.gauss₁.1 (Fin.natAdd N i)
  rw [normValuation_apply, Fin.append_right] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem norm_secondChartRingHom_secondScale_mul_div_le_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)‖ ≤ 1 := by
  rw [norm_mul, norm_div, norm_secondChartRingHom_secondScale, norm_familyParams_eq_one]
  have hu : ‖Y.u‖ = Y.ru := by rw [← coe_nnnorm, nnnorm_gaussVariable]
  rw [hu]
  have h1 := X.ν_le.1
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
  have h1' : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by exact_mod_cast h1
  rw [mul_one_div, div_le_one hr]
  nlinarith [norm_nonneg ((X.ν₂ : K) : Ω)]

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
