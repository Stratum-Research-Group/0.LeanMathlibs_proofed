import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericAtIdentityPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem mem_adjoinParams_of_mem_productChartRing (C : ValuationChart (normValuation Ω) K) : ∀ f ∈ productChartRing C a, f ∈ adjoinParams K a := by
  have hle : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ (adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    refine sup_le (fun f hf => (le_sup_left : K ≤ adjoinParams K a) (mem_of_mem_valuationChart_ring C f hf)) ?_
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)
  rintro f ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (hle hg) (hle hh)

theorem isGenericParameter_identityPoint : GenericAtIdentityPoint (X := X) (Y := Y) := by
  intro Z
  have hA := Y.gauss
  have hu : ‖Y.u‖₊ = Y.ru := by simpa using hA.1 (Fin.castAdd (X.e + X.e) 0)
  have hs : ∀ i, ‖Y.s' i‖₊ = 1 := fun i => by simpa using hA.1 (Fin.natAdd 1 (Fin.castAdd X.e i))
  have hu0 : Y.u ≠ 0 := by
    intro h; rw [h, nnnorm_zero] at hu; exact (ne_of_lt Y.ru_pos) hu
  have h2 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) ![Y.u]).val (Fin.append Y.s' Y.c) 1 :=
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append hA
  have h3 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) ![Y.u]).val Y.s' 1 := MonomialElements.isGaussTuple_of_append h2
  have hle : adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Y.s' ≤
      adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    have l1 : adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
        adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := le_sup_left
    refine le_trans ?_ l1
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_sup_left (a := adjoinParams K a)
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; fin_cases i
      exact (le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K a) _) (subset_adjoin k _ ⟨Fin.castAdd (X.e + X.e) 0, by simp⟩)
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      exact (le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K a) _)
        (subset_adjoin k _ ⟨Fin.natAdd 1 (Fin.castAdd X.e i), by simp⟩)
  have h4 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Y.s').val Z.b Z.r := MonomialElements.isGaussTuple_of_le hle Z.gauss
  have h5 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Z.b).val Y.s' 1 := MonomialElements.isGaussTuple_adjoinParams_swap h3 h4
  set L₂ := adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Z.b with hL₂
  have hRa : ∀ f ∈ productChartRing X.C₁ a, f ∈ L₂ := fun f hf =>
    (le_sup_left.trans le_sup_left : adjoinParams K a ≤ L₂) (mem_adjoinParams_of_mem_productChartRing X.C₁ f hf)
  have hv : ∀ i, BallDynamics.allVars Z i ∈ L₂ := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact (le_sup_left : adjoinParams (adjoinParams K a) ![Y.u] ≤ L₂)
        ((le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K a) ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩))
    · simp only [BallDynamics.allVars, Fin.cons_succ]
      exact (le_sup_right : adjoin k _ ≤ L₂) (subset_adjoin k _ ⟨j, rfl⟩)
  let ι : productChartRing X.C₁ a →+* L₂ :=
    { toFun := fun f => ⟨f, hRa f f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ : MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a) →+* L₂ := eval₂Hom ι fun i => ⟨BallDynamics.allVars Z i, hv i⟩
  have hφ : (L₂.val : L₂ →+* Ω).comp φ = eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (BallDynamics.allVars Z) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ, ι]
    · intro i; simp [φ]
  refine ⟨rfl, fun i => ?_, fun q d => ?_⟩
  · have : ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i) * (BallDynamics.identityPoint Z).2 0 = Y.s' i := by
      show Y.s' i / Y.u * Y.u = Y.s' i; field_simp
    rw [this, ← coe_nnnorm, hs i]; simp
  · have hsx : (fun i => ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i) * (BallDynamics.identityPoint Z).2 0) = Y.s' := by
      funext i; show Y.s' i / Y.u * Y.u = Y.s' i; field_simp
    rw [hsx]
    have hg := h5.2 (q.map φ) d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.coeff_map,
      MvPolynomial.eval₂_map] at hg
    have e1 : (L₂.val : L₂ → Ω) (φ (q.coeff d)) = eval₂ ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (BallDynamics.allVars Z) (q.coeff d) := by
      have := congrArg (fun F => F (q.coeff d)) hφ; simpa using this
    have e2 : (L₂.val : L₂ →+* Ω).comp φ = eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (BallDynamics.allVars Z) := hφ
    rw [e2, e1] at hg
    show ‖_‖ ≤ ‖_‖
    exact_mod_cast hg

theorem existsStableToricRefinement_of_ballNorms_of_productChart (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hPreservesBallNorms : FamilyPreservesBallNorms (X := X) (Y := Y)) (hBT : MonomialBoundsOfTorusAutomorphisms (X := X) (Y := Y)) :
    BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y) :=
  existsStableToricRefinement_of_genericAtIdentityPoint hToricRefinementEventuallyStable hStabilityProperties hP1 hLF isGenericParameter_identityPoint hPreservesBallNorms hBT

end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
