import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussExtensionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isGaussTuple_letterVar_adjoinParams (Y : PushedValuationData X) : IsGaussTuple (normValuation Ω) (adjoinParams K ![Y.u]).val Y.s' 1 := by
  have h1 := AppendedGaussTuple.isGaussTuple_of_le (le_sup_left : K ≤ adjoinParams K a) Y.gauss
  have h2 := AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append h1
  exact MonomialElements.isGaussTuple_of_append h2

theorem isGaussTuple_letterVar (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) (gaussExtensionField Z).val Y.s' 1 := by
  have hle : adjoinParams (adjoinParams K ![Y.u]) Y.s' ≤
      adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    have hK : K ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
      le_trans le_sup_left le_sup_left
    have hT : ∀ j, Fin.append ![Y.u] (Fin.append Y.s' Y.c) j ∈
        adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := fun j =>
      (le_sup_right : _ ≤ adjoinParams (adjoinParams K a) _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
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
  have h2 := AppendedGaussTuple.isGaussTuple_of_le hle Z.gauss
  exact MonomialElements.isGaussTuple_adjoinParams_swap (isGaussTuple_letterVar_adjoinParams Y) h2

theorem isGaussPoint_inclusionPoint (Z : LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussPoint (inclusionPoint Z) Y.s' := by
  have hG := isGaussTuple_letterVar Z
  refine ⟨fun i => ?_, fun q d => ?_⟩
  · have := hG.1 i
    rw [NormedField.valuation_apply] at this
    have h : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, this]; simp
    exact h.le
  · have h := hG.2 (MvPolynomial.map (extensionValuation Z).integer.subtype q) d
    rw [coeff_map, eval₂_map] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one,
      NormedField.valuation_apply] at h
    have h' : ‖inclusionPoint Z (q.coeff d)‖₊ ≤ ‖evalPoint (inclusionPoint Z) Y.s' q‖₊ := h
    exact_mod_cast h'

noncomputable def pushedVarInteger (Z : LaterGaussExtension Y) : (extensionValuation Z).integer :=
  ⟨⟨Y.u, radiusVar_mem_gaussExtensionField Z⟩, (mem_extensionValuation_integer_iff Z _).2 (by
    show ‖Y.u‖ ≤ 1
    have := normValuation_distinguishedVar Y
    rw [NormedField.valuation_apply] at this
    rw [← coe_nnnorm, this]; exact_mod_cast Y.ru_lt.le)⟩

theorem nnnorm_inclusionPoint_radiusVarInteger (Z : LaterGaussExtension Y) : ‖inclusionPoint Z (pushedVarInteger Z)‖₊ = Y.ru := by
  have := normValuation_distinguishedVar Y
  rw [NormedField.valuation_apply] at this
  exact this

theorem radiusVarInteger_ne_zero (Z : LaterGaussExtension Y) : pushedVarInteger Z ≠ 0 := by
  intro h
  have := nnnorm_inclusionPoint_radiusVarInteger Z
  rw [h, map_zero, nnnorm_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem exists_extensionValuation_lt (Z : LaterGaussExtension Y) : ∀ θ : ℝ, 0 < θ →
    ∃ ϖ : (extensionValuation Z).integer, ϖ ≠ 0 ∧ (extensionValuation Z (ϖ : gaussExtensionField Z) : ℝ) < θ ∧ extensionValuation Z (ϖ : gaussExtensionField Z) < 1 := by
  intro θ hθ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hθ (show (Y.ru : ℝ) < 1 by exact_mod_cast Y.ru_lt)
  have hv : extensionValuation Z ((pushedVarInteger Z ^ (m + 1) : (extensionValuation Z).integer) : gaussExtensionField Z) = Y.ru ^ (m + 1) := by
    rw [← nnnorm_inclusionPoint, map_pow, nnnorm_pow, nnnorm_inclusionPoint_radiusVarInteger]
  refine ⟨pushedVarInteger Z ^ (m + 1), pow_ne_zero _ (radiusVarInteger_ne_zero Z), ?_, ?_⟩
  · rw [hv, NNReal.coe_pow]
    refine lt_of_le_of_lt ?_ hm
    exact pow_le_pow_of_le_one (by positivity) (by exact_mod_cast Y.ru_lt.le) (Nat.le_succ m)
  · rw [hv]; exact pow_lt_one₀ (by positivity) Y.ru_lt (Nat.succ_ne_zero m)

theorem inclusionPoint_injective (Z : LaterGaussExtension Y) : Function.Injective (inclusionPoint Z) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

theorem evalPoint_radiusVar_mul_letterVar_injective (Z : LaterGaussExtension Y) : Function.Injective (evalPoint (inclusionPoint Z) fun i => Y.u * Y.s' i) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro q hq
  have e1 : evalPoint (inclusionPoint Z) (fun i => Y.u * Y.s' i) q = evalPoint (inclusionPoint Z) Y.s' (scaleVars (pushedVarInteger Z) q) := by
    have := congrArg (fun φ => φ q) (HenselSolutions.evalPoint_comp_scaleVars (inclusionPoint Z) Y.s' (pushedVarInteger Z))
    simp only [RingHom.comp_apply] at this
    exact this.symm
  rw [e1] at hq
  refine MvPolynomial.ext _ _ fun d => ?_
  have h := (isGaussPoint_inclusionPoint Z).2 (scaleVars (pushedVarInteger Z) q) d
  rw [hq, norm_zero, coeff_scaleVars, map_mul, norm_mul] at h
  have h1 : ‖inclusionPoint Z (pushedVarInteger Z ^ d.degree)‖ ≠ 0 := by
    rw [map_pow, norm_pow]; exact pow_ne_zero _ (by
      rw [← coe_nnnorm, nnnorm_inclusionPoint_radiusVarInteger]; exact_mod_cast (ne_of_gt Y.ru_pos))
  have h2 : ‖inclusionPoint Z (q.coeff d)‖ = 0 :=
    (mul_eq_zero.1 (le_antisymm h (by positivity))).resolve_left h1
  rw [norm_eq_zero] at h2
  rw [MvPolynomial.coeff_zero_apply]
  exact inclusionPoint_injective Z (by rw [h2]; exact (map_zero _).symm)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
