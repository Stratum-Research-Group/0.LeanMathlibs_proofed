import Desingularization.LogResolution.StableChartRefinement.GroundPolynomialNear
import Desingularization.LogResolution.StableChartRefinement.SecondChartRingHom
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem letterMove_eq_secondPointMap [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hU : Z.LiesUnder π Q₀)
    (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) :
    X.mΘ true c Q₀ ⟨((b : K) : Ω), centerRing_firstChart_le_centerSubalgebraAdjoin X b.2⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π))
        fun i => restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π) X.ν₂ * c i) b := by
  have e := eq_extendedSecondChartPoint_comp_of_liesUnder hB Z hGaussTupleAdjoin hGQ π Q₀ hU
  have hm := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) _ (isCentredPoint_extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π hπ)).1 true c hc
  rw [← hm, e]
  rfl

theorem secondChartRingHom_mem_subalgebra (E : InvariantHenselization Z g) (r : centerSubring X.C₂) : secondChartRingHom Y r ∈ E.S := by
  rw [secondChartRingHom_eq_extendedPoint Z r]
  exact E.adjoin_le (centerRing_chart_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X r.2)))

theorem restrictToCenterSubring_extendedSecondChartPoint_eq [CompleteSpace Ω] (hB : IsLargeHahnField k Ω)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) (r : centerSubring X.C₂) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ (E.restrictToAdjoin σ)) r = σ ⟨secondChartRingHom Y r, secondChartRingHom_mem_subalgebra E r⟩ := by
  have hb : ((r : K) : Ω) ∈ X.C₂.R := r.2
  have hS : ((r : K) : Ω) ∈ secondChartAdjoin X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hb
  show extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ _ ⟨((r : K) : Ω), _⟩ = _
  rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ _ _ hS, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin _ _ hb, InvariantHenselization.restrictToAdjoin_apply]
  congr 1
  apply Subtype.ext
  show Z.Qb _ = secondChartRingHom Y r
  rw [secondChartRingHom_eq_extendedPoint Z r]

theorem secondChartRingHom_secondScale_div_mem_chart (Z : GaussExtension Y) : secondChartRingHom Y X.ν₂ / Y.u ∈ Z.R₁.R := by
  have h3 : X.C₃.IsMonomial ((X.ν₃ : K) : Ω) := (X.h₃ true).mono
  have hν3 : ((X.ν₃ : K) : Ω) ≠ 0 := h3.ne_zero
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := nnnorm_gaussVariable Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  let f23 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_thirdChart Z X.ratio.1⟩
  let f3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_thirdChart Z X.ν₃.2⟩
  let f2 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_secondChart Z _ X.ν₂.2⟩
  let fu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩
  have hnu := Z.nu (f3 / fu) rfl
  have hprod : ∏ i, Z.R₁.x i ∈ Z.R₁.R := prod_mem fun i _ => (Z.R₁.x_mem i).1
  have hprod0 : ∏ i, Z.R₁.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Z.R₁.monomialCoords_ne_zero i
  have m1 : Z.Qb (f3 / fu) ∈ Z.R₁.R := by
    have := mul_mem hnu hprod
    rwa [div_mul_cancel₀ _ hprod0] at this
  have m2 : Z.Qb f23 ∈ Z.R₁.R := extendedPoint_mem_centerRing_chart Z X.ratio.1
  have key : f23 * (f3 / fu) = f2 / fu := by
    apply Subtype.ext
    show ((X.ν₂ : K) : Ω) / ((X.ν₃ : K) : Ω) * (((X.ν₃ : K) : Ω) / Y.u) = ((X.ν₂ : K) : Ω) / Y.u
    field_simp
  have e : secondChartRingHom Y X.ν₂ / Y.u = Z.Qb f23 * Z.Qb (f3 / fu) := by
    rw [← map_mul, key, map_div₀, secondChartRingHom_eq_extendedPoint Z X.ν₂]
    show _ = _ / Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩
    rw [extendedPoint_gaussVariable Z]
    rfl
  rw [e]
  exact mul_mem m2 m1

theorem secondScale_mul_div_mem_subalgebra (E : InvariantHenselization Z g) (i : Fin X.e) : secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) ∈ E.S := by
  have e : secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) = secondChartRingHom Y X.ν₂ / Y.u * Y.c i := by ring
  rw [e]
  exact mul_mem (E.adjoin_le (centerRing_chart_le_centerSubalgebraAdjoin Z (secondChartRingHom_secondScale_div_mem_chart Z))) (E.parameter i).2

def pointCodRestrict (E : InvariantHenselization Z g) : centerSubring X.C₂ →+* E.S := (secondChartRingHom Y).codRestrict E.S (secondChartRingHom_mem_subalgebra E)

def scaledParameter (E : InvariantHenselization Z g) (i : Fin X.e) : E.S := ⟨secondChartRingHom Y X.ν₂ * (Y.c i / Y.u), secondScale_mul_div_mem_subalgebra E i⟩

def evalPointHom (E : InvariantHenselization Z g) : MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* E.S := eval₂Hom (pointCodRestrict E) (scaledParameter E)

theorem val_comp_evalPointHom_eq_evalPoint (E : InvariantHenselization Z g) : (E.S.val : E.S →+* Ω).comp (evalPointHom E) =
    Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint, pointCodRestrict]
  · intro i; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint, scaledParameter]

theorem comp_evalPointHom_eq_evalPoint (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) : (σ : E.S →+* Ω).comp (evalPointHom E) =
    Desingularization.HenselianFunctions.evalPoint ((σ : E.S →+* Ω).comp (pointCodRestrict E)) (fun i => σ (scaledParameter E i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [evalPointHom, Desingularization.HenselianFunctions.evalPoint]

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
