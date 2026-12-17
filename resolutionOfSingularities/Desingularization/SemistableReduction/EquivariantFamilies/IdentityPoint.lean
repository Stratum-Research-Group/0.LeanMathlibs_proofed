import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.EquivariantFamilies.ParameterGaussField
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.HenselianFunctions.HenselLemma

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isGaussTuple_pushVariables_adjoinTuple_parameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val Y.s' 1 := by
  have h1 := GaussTupleAppend.isGaussTuple_of_le (le_sup_left : K ≤ adjoinTuple K a) Y.gauss
  have h2 := GaussTupleAppend.isGaussTuple_sup_adjoin_of_append h1
  exact MonomialElements.isGaussTuple_of_append_left h2

theorem isGaussTuple_pushVariables_parameterGaussField (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) (parameterGaussField Z).val Y.s' 1 := by
  have hle : adjoinTuple (adjoinTuple K ![Y.u]) Y.s' ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    have hK : K ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
      le_trans le_sup_left le_sup_left
    have hT : ∀ j, Fin.append ![Y.u] (Fin.append Y.s' Y.c) j ∈
        adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := fun j =>
      (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K a) _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    refine sup_le (sup_le hK ?_) ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := hT (Fin.castAdd (X.e + X.e) 0)
      simp only [Fin.append_left] at this
      simpa using this
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := hT (Fin.natAdd 1 (Fin.castAdd X.e i))
      simp only [Fin.append_right, Fin.append_left] at this
      exact this
  have h2 := GaussTupleAppend.isGaussTuple_of_le hle Z.gauss
  exact MonomialElements.isGaussTuple_adjoinTuple_swap (isGaussTuple_pushVariables_adjoinTuple_parameter Y) h2

theorem isGaussPoint_identityPoint (Z : LaterGaussExtension Y) : Desingularization.HenselianFunctions.IsGaussPoint (identityPoint Z) Y.s' := by
  have hG := isGaussTuple_pushVariables_parameterGaussField Z
  refine ⟨fun i => ?_, fun q d => ?_⟩
  · have := hG.1 i
    rw [NormedField.valuation_apply] at this
    have h : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, this]; simp
    exact h.le
  · have h := hG.2 (MvPolynomial.map (restrictedValuation Z).integer.subtype q) d
    rw [coeff_map, eval₂_map] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one,
      NormedField.valuation_apply] at h
    have h' : ‖identityPoint Z (q.coeff d)‖₊ ≤ ‖Desingularization.HenselianFunctions.evalPoint (identityPoint Z) Y.s' q‖₊ := h
    exact_mod_cast h'

noncomputable def parameterInteger (Z : LaterGaussExtension Y) : (restrictedValuation Z).integer :=
  ⟨⟨Y.u, parameter_mem_parameterGaussField Z⟩, (mem_restrictedValuation_integer_iff Z _).2 (by
    show ‖Y.u‖ ≤ 1
    have := normValuation_parameter Y
    rw [NormedField.valuation_apply] at this
    rw [← coe_nnnorm, this]; exact_mod_cast Y.ru_lt.le)⟩

theorem nnnorm_identityPoint_parameterInteger (Z : LaterGaussExtension Y) : ‖identityPoint Z (parameterInteger Z)‖₊ = Y.ru := by
  have := normValuation_parameter Y
  rw [NormedField.valuation_apply] at this
  exact this

theorem parameterInteger_ne_zero (Z : LaterGaussExtension Y) : parameterInteger Z ≠ 0 := by
  intro h
  have := nnnorm_identityPoint_parameterInteger Z
  rw [h, map_zero, nnnorm_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem exists_integer_ne_zero_restrictedValuation_lt (Z : LaterGaussExtension Y) : ∀ θ : ℝ, 0 < θ →
    ∃ ϖ : (restrictedValuation Z).integer, ϖ ≠ 0 ∧ (restrictedValuation Z (ϖ : parameterGaussField Z) : ℝ) < θ ∧ restrictedValuation Z (ϖ : parameterGaussField Z) < 1 := by
  intro θ hθ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hθ (show (Y.ru : ℝ) < 1 by exact_mod_cast Y.ru_lt)
  have hv : restrictedValuation Z ((parameterInteger Z ^ (m + 1) : (restrictedValuation Z).integer) : parameterGaussField Z) = Y.ru ^ (m + 1) := by
    rw [← nnnorm_identityPoint, map_pow, nnnorm_pow, nnnorm_identityPoint_parameterInteger]
  refine ⟨parameterInteger Z ^ (m + 1), pow_ne_zero _ (parameterInteger_ne_zero Z), ?_, ?_⟩
  · rw [hv, NNReal.coe_pow]
    refine lt_of_le_of_lt ?_ hm
    exact pow_le_pow_of_le_one (by positivity) (by exact_mod_cast Y.ru_lt.le) (Nat.le_succ m)
  · rw [hv]; exact pow_lt_one₀ (by positivity) Y.ru_lt (Nat.succ_ne_zero m)

theorem identityPoint_injective (Z : LaterGaussExtension Y) : Function.Injective (identityPoint Z) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem evalPoint_parameter_mul_pushVariables_injective (Z : LaterGaussExtension Y) : Function.Injective (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) fun i => Y.u * Y.s' i) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro q hq
  have e1 : Desingularization.HenselianFunctions.evalPoint (identityPoint Z) (fun i => Y.u * Y.s' i) q = Desingularization.HenselianFunctions.evalPoint (identityPoint Z) Y.s' (Desingularization.HenselianFunctions.scaleVars (parameterInteger Z) q) := by
    have := congrArg (fun φ => φ q) (Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars (identityPoint Z) Y.s' (parameterInteger Z))
    simp only [RingHom.comp_apply] at this
    exact this.symm
  rw [e1] at hq
  refine MvPolynomial.ext _ _ fun d => ?_
  have h := (isGaussPoint_identityPoint Z).2 (Desingularization.HenselianFunctions.scaleVars (parameterInteger Z) q) d
  rw [hq, norm_zero, Desingularization.HenselianFunctions.HenselLemma.coeff_scaleVars, map_mul, norm_mul] at h
  have h1 : ‖identityPoint Z (parameterInteger Z ^ d.degree)‖ ≠ 0 := by
    rw [map_pow, norm_pow]; exact pow_ne_zero _ (by
      rw [← coe_nnnorm, nnnorm_identityPoint_parameterInteger]; exact_mod_cast (ne_of_gt Y.ru_pos))
  have h2 : ‖identityPoint Z (q.coeff d)‖ = 0 :=
    (mul_eq_zero.1 (le_antisymm h (by positivity))).resolve_left h1
  rw [norm_eq_zero] at h2
  rw [MvPolynomial.coeff_zero_apply]
  exact identityPoint_injective Z (by rw [h2]; exact (map_zero _).symm)

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
