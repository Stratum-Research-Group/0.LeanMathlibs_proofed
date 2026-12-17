import Desingularization.SemistableReduction.StableCharts.HenselianFunctionValues
import Desingularization.SemistableReduction.StableCharts.SecondChartRingHom
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

variable {Z : LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem letterMove_eq_secondExtensionMap [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (Q₀ : productChartRing X.C₁ a →ₐ[k] Ω) (hU : Z.IsPointUnder π Q₀)
    (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ) (b : chartSubring X.C₁) :
    X.mΘ true c Q₀ ⟨((b : K) : Ω), firstChart_le_productChartRing X b.2⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π))
        fun i => restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π) X.ν₂ * c i) b := by
  have e := eq_secondChartLocPoint_comp_of_isPointUnder hB Z hGaussTupleAdjoin hGQ π Q₀ hU
  have hm := (X.mΘ_eq productChartRing_firstChart_le_secondChart (firstChart_le_productChartRing X) (secondChart_localRing_le_productChartRing X) _ (isCentredPoint_secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π hπ)).1 true c hc
  rw [← hm, e]
  rfl

theorem secondChartRingHom_mem_subalgebra (E : StableHenselization Z g) (r : chartSubring X.C₂) : secondChartRingHom Y r ∈ E.S := by
  rw [secondChartRingHom_eq_extendedEmbedding Z r]
  exact E.baseRing_le (chart_le_productChartRing Z (extendedEmbedding_mem_chart_localRing Z (secondChart_le_thirdChart X r.2)))

theorem restrictToChartRing_secondChartLocPoint_restrictBase [CompleteSpace Ω] (hB : LargeField k Ω)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) (r : chartSubring X.C₂) :
    restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (secondChartLocPoint hB Z hGaussTupleAdjoin hGQ (E.restrictBase σ)) r = σ ⟨secondChartRingHom Y r, secondChartRingHom_mem_subalgebra E r⟩ := by
  have hb : ((r : K) : Ω) ∈ X.C₂.R := r.2
  have hS : ((r : K) : Ω) ∈ secondChartAdjoinParams X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hb
  show secondChartLocPoint hB Z hGaussTupleAdjoin hGQ _ ⟨((r : K) : Ω), _⟩ = _
  rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ _ _ hS, secondChartAdjoinPoint_of_mem_localRing Z hGaussTupleAdjoin _ _ hb, StableHenselization.restrictBase_apply]
  congr 1
  apply Subtype.ext
  show Z.Qb _ = secondChartRingHom Y r
  rw [secondChartRingHom_eq_extendedEmbedding Z r]

theorem secondNormalizer_div_parameter_mem_chart (Z : LaterGaussExtension Y) : secondChartRingHom Y X.ν₂ / Y.u ∈ Z.R₁.R := by
  have h3 : X.C₃.IsMonomial ((X.ν₃ : K) : Ω) := (X.h₃ true).mono
  have hν3 : ((X.ν₃ : K) : Ω) ≠ 0 := h3.ne_zero
  have hu0 : Y.u ≠ 0 := by
    intro h; have hn := nnnorm_parameter Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  let f23 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_thirdChart Z X.ratio.1⟩
  let f3 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_thirdChart Z X.ν₃.2⟩
  let f2 : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, mem_adjoinTuple_of_mem_secondChart Z _ X.ν₂.2⟩
  let fu : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, parameter_mem_adjoinTuple Z⟩
  have hnu := Z.nu (f3 / fu) rfl
  have hprod : ∏ i, Z.R₁.x i ∈ Z.R₁.R := prod_mem fun i _ => (Z.R₁.x_mem i).1
  have hprod0 : ∏ i, Z.R₁.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Z.R₁.monomialCoordinates_ne_zero i
  have m1 : Z.Qb (f3 / fu) ∈ Z.R₁.R := by
    have := mul_mem hnu hprod
    rwa [div_mul_cancel₀ _ hprod0] at this
  have m2 : Z.Qb f23 ∈ Z.R₁.R := extendedEmbedding_mem_chart_localRing Z X.ratio.1
  have key : f23 * (f3 / fu) = f2 / fu := by
    apply Subtype.ext
    show ((X.ν₂ : K) : Ω) / ((X.ν₃ : K) : Ω) * (((X.ν₃ : K) : Ω) / Y.u) = ((X.ν₂ : K) : Ω) / Y.u
    field_simp
  have e : secondChartRingHom Y X.ν₂ / Y.u = Z.Qb f23 * Z.Qb (f3 / fu) := by
    rw [← map_mul, key, map_div₀, secondChartRingHom_eq_extendedEmbedding Z X.ν₂]
    show _ = _ / Z.Qb ⟨Y.u, parameter_mem_adjoinTuple Z⟩
    rw [extendedEmbedding_parameter Z]
    rfl
  rw [e]
  exact mul_mem m2 m1

theorem secondNormalizer_mul_div_parameter_mem_subalgebra (E : StableHenselization Z g) (i : Fin X.e) : secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) ∈ E.S := by
  have e : secondChartRingHom Y X.ν₂ * (Y.c i / Y.u) = secondChartRingHom Y X.ν₂ / Y.u * Y.c i := by ring
  rw [e]
  exact mul_mem (E.baseRing_le (chart_le_productChartRing Z (secondNormalizer_div_parameter_mem_chart Z))) (E.param i).2

def pointToHenselization (E : StableHenselization Z g) : chartSubring X.C₂ →+* E.S := (secondChartRingHom Y).codRestrict E.S (secondChartRingHom_mem_subalgebra E)

def scaledParam (E : StableHenselization Z g) (i : Fin X.e) : E.S := ⟨secondChartRingHom Y X.ν₂ * (Y.c i / Y.u), secondNormalizer_mul_div_parameter_mem_subalgebra E i⟩

def polynomialPoint (E : StableHenselization Z g) : MvPolynomial (Fin X.e) (chartSubring X.C₂) →+* E.S := eval₂Hom (pointToHenselization E) (scaledParam E)

theorem val_comp_polynomialPoint (E : StableHenselization Z g) : (E.S.val : E.S →+* Ω).comp (polynomialPoint E) =
    Desingularization.HenselianFunctions.evalPoint (secondChartRingHom Y) (fun i => secondChartRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [polynomialPoint, Desingularization.HenselianFunctions.evalPoint, pointToHenselization]
  · intro i; simp [polynomialPoint, Desingularization.HenselianFunctions.evalPoint, scaledParam]

theorem comp_polynomialPoint_eq_evalPoint (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) : (σ : E.S →+* Ω).comp (polynomialPoint E) =
    Desingularization.HenselianFunctions.evalPoint ((σ : E.S →+* Ω).comp (pointToHenselization E)) (fun i => σ (scaledParam E i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [polynomialPoint, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [polynomialPoint, Desingularization.HenselianFunctions.evalPoint]

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
