import Desingularization.SemistableReduction.StableCharts.GenericBaseParameter
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem mem_adjoinTuple_of_mem_productChartRing (C : MonomialChart (normValuation Ω) K) : ∀ f ∈ productChartRing C a, f ∈ adjoinTuple K a := by
  have hle : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple K a).toSubalgebra := by
    refine sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_localRing C f hf)) ?_
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)
  rintro f ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (hle hg) (hle hh)

theorem baseParamGenericAtId : BaseParamGenericAtId (X := X) (Y := Y) := by
  intro Z
  have hA := Y.gauss
  have hu : ‖Y.u‖₊ = Y.ru := by simpa using hA.1 (Fin.castAdd (X.e + X.e) 0)
  have hs : ∀ i, ‖Y.s' i‖₊ = 1 := fun i => by simpa using hA.1 (Fin.natAdd 1 (Fin.castAdd X.e i))
  have hu0 : Y.u ≠ 0 := by
    intro h; rw [h, nnnorm_zero] at hu; exact (ne_of_lt Y.ru_pos) hu
  have h2 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) ![Y.u]).val (Fin.append Y.s' Y.c) 1 :=
    Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_of_append hA
  have h3 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) ![Y.u]).val Y.s' 1 := MonomialElements.isGaussTuple_of_append_left h2
  have hle : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Y.s' ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    have l1 : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
        adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := le_sup_left
    refine le_trans ?_ l1
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_sup_left (a := adjoinTuple K a)
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; fin_cases i
      exact (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K a) _) (subset_adjoin k _ ⟨Fin.castAdd (X.e + X.e) 0, by simp⟩)
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      exact (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K a) _)
        (subset_adjoin k _ ⟨Fin.natAdd 1 (Fin.castAdd X.e i), by simp⟩)
  have h4 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Y.s').val Z.b Z.r := MonomialElements.isGaussTuple_of_le hle Z.gauss
  have h5 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val Y.s' 1 := MonomialElements.isGaussTuple_adjoinTuple_swap h3 h4
  set L₂ := adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b with hL₂
  have hRa : ∀ f ∈ productChartRing X.C₁ a, f ∈ L₂ := fun f hf =>
    (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ L₂) (mem_adjoinTuple_of_mem_productChartRing X.C₁ f hf)
  have hv : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ L₂ := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact (le_sup_left : adjoinTuple (adjoinTuple K a) ![Y.u] ≤ L₂)
        ((le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K a) ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩))
    · simp only [TowerExtensions.parameterAndGaussVariables, Fin.cons_succ]
      exact (le_sup_right : adjoin k _ ≤ L₂) (subset_adjoin k _ ⟨j, rfl⟩)
  let ι : productChartRing X.C₁ a →+* L₂ :=
    { toFun := fun f => ⟨f, hRa f f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ : MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a) →+* L₂ := eval₂Hom ι fun i => ⟨TowerExtensions.parameterAndGaussVariables Z i, hv i⟩
  have hφ : (L₂.val : L₂ →+* Ω).comp φ = eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (TowerExtensions.parameterAndGaussVariables Z) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ, ι]
    · intro i; simp [φ]
  refine ⟨rfl, fun i => ?_, fun q d => ?_⟩
  · have : ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i) * (TowerExtensions.identityPoint Z).2 0 = Y.s' i := by
      show Y.s' i / Y.u * Y.u = Y.s' i; field_simp
    rw [this, ← coe_nnnorm, hs i]; simp
  · have hsx : (fun i => ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i) * (TowerExtensions.identityPoint Z).2 0) = Y.s' := by
      funext i; show Y.s' i / Y.u * Y.u = Y.s' i; field_simp
    rw [hsx]
    have hg := h5.2 (q.map φ) d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.coeff_map,
      MvPolynomial.eval₂_map] at hg
    have e1 : (L₂.val : L₂ → Ω) (φ (q.coeff d)) = eval₂ ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (TowerExtensions.parameterAndGaussVariables Z) (q.coeff d) := by
      have := congrArg (fun F => F (q.coeff d)) hφ; simpa using this
    have e2 : (L₂.val : L₂ →+* Ω).comp φ = eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (TowerExtensions.parameterAndGaussVariables Z) := hφ
    rw [e2, e1] at hg
    show ‖_‖ ≤ ‖_‖
    exact_mod_cast hg

theorem existsStableToricRefinement_of_stabilityCriteriaHold (hStableToricRefinementOfBallBound : ExistsStableToricRefinementOfBallBound k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityCriteriaHold k Ω) (hP1 : ExistsProductChart k Ω)
    (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hBallNormTransferFamilies : BallNormTransferFamilies (X := X) (Y := Y)) (hBT : BallNormTransferTori (X := X) (Y := Y)) :
    TowerExtensions.ExistsStableToricRefinement (X := X) (Y := Y) :=
  existsStableToricRefinement_of_baseParamGenericAtId hStableToricRefinementOfBallBound hStabilityCriteriaHold hP1 hLF baseParamGenericAtId hBallNormTransferFamilies hBT

end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
