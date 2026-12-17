import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.InclusionPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_le_norm_radiusVar_of_radius_mul_le_one {ν : K} (hν : X.ρ * ‖(ν : Ω)‖₊ ≤ 1) : ‖(ν : Ω)‖ ≤ ‖Y.u‖ := by
  have hu : ‖Y.u‖₊ = Y.ru := by
    have := normValuation_distinguishedVar Y
    rwa [NormedField.valuation_apply] at this
  have h : X.ρ * ‖(ν : Ω)‖₊ < X.ρ * Y.ru := lt_of_le_of_lt hν Y.ru_gt
  have h2 : ‖(ν : Ω)‖₊ < Y.ru := lt_of_mul_lt_mul_left h (by positivity)
  rw [← coe_nnnorm, ← coe_nnnorm (Y.u), hu]
  exact_mod_cast h2.le

noncomputable def secondScaleDivPushedVar (Z : LaterGaussExtension Y) : (extensionValuation Z).integer := divPushedVar Z (X.ν₂ : K) (norm_le_norm_radiusVar_of_radius_mul_le_one X.ν_le.1)
noncomputable def fourthScaleDivPushedVar (Z : LaterGaussExtension Y) : (extensionValuation Z).integer := divPushedVar Z (X.ν₄ : K) (norm_le_norm_radiusVar_of_radius_mul_le_one X.ν_le.2.2)

noncomputable def secondExtensionEval (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) (π : MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) : Ω :=
  X.T₂ true (π.comp (scaleVarsMap Z X.C₂ X.e (secondScaleDivPushedVar Z))) b
noncomputable def fourthExtensionEval (Z : LaterGaussExtension Y) (b : chartSubring X.C₃) (π : MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) : Ω :=
  X.T₄ (π.comp (scaleVarsMap Z X.C₄ X.e (fourthScaleDivPushedVar Z))) b

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isHenselianFunction_secondExtensionEval (hB : HenselianFunctionsForCompleteAlgClosed.{u}) (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e) (secondExtensionEval Z b) := by
  let b' : chartSubring X.C₂ := ⟨(b : K), (X.h₂ true).le.1.1 b.2⟩
  exact ⟨_, isHenselianFunctionWithResidue_comp hB _ _ _ (extendedMaximalIdeal_le_comap_scaleVarsMap Z X.C₂ X.e (secondScaleDivPushedVar Z)) _ _ ((X.h₂ true).hf b b' rfl)⟩

theorem isHenselianFunction_fourthExtensionEval (hB : HenselianFunctionsForCompleteAlgClosed.{u}) (Z : LaterGaussExtension Y) (b : chartSubring X.C₃) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e) (fourthExtensionEval Z b) := by
  let b' : chartSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 b.2⟩
  exact ⟨_, isHenselianFunctionWithResidue_comp hB _ _ _ (extendedMaximalIdeal_le_comap_scaleVarsMap Z X.C₄ X.e (fourthScaleDivPushedVar Z)) _ _ (X.h₄.hf b b' rfl)⟩

theorem isIsometricPoint_val : IsIsometricPoint (restrictValuation (normValuation Ω) K) (K.val) := fun f => by
  simp [restrictValuation, NormedField.valuation_apply]

theorem radiusVar_ne_zero (Y : PushedValuationData X) : Y.u ≠ 0 := by
  intro h0
  have := normValuation_distinguishedVar Y
  rw [h0, map_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem secondExtensionEval_evalPoint_radiusVar (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) :
    secondExtensionEval Z b (evalPoint (inclusionPoint Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_inclusionPoint Z).1
  have h := (X.h₂ true).act K.val Y.s' isIsometricPoint_val hs
  have e1 : (evalPoint (inclusionPoint Z) fun i => Y.u * Y.s' i).comp (scaleVarsMap Z X.C₂ X.e (secondScaleDivPushedVar Z)) =
      evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun l => K.val (X.ν₂ : K) * Y.s' l := by
    rw [evalPoint_comp_scaleVarsMap]
    congr 1
    funext i
    show ((X.ν₂ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₂ : K) : Ω) * Y.s' i
    field_simp [radiusVar_ne_zero Y]
  rw [secondExtensionEval, e1, h]
  rfl

theorem fourthExtensionEval_evalPoint_radiusVar (Z : LaterGaussExtension Y) (b : chartSubring X.C₃) :
    fourthExtensionEval Z b (evalPoint (inclusionPoint Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_inclusionPoint Z).1
  have h := X.h₄.act K.val Y.s' isIsometricPoint_val hs
  have e1 : (evalPoint (inclusionPoint Z) fun i => Y.u * Y.s' i).comp (scaleVarsMap Z X.C₄ X.e (fourthScaleDivPushedVar Z)) =
      evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun l => K.val (X.ν₄ : K) * Y.s' l := by
    rw [evalPoint_comp_scaleVarsMap]
    congr 1
    funext i
    show ((X.ν₄ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₄ : K) : Ω) * Y.s' i
    field_simp [radiusVar_ne_zero Y]
  rw [fourthExtensionEval, e1, h]
  rfl

theorem secondExtensionEval_eq_fourthExtensionEval (hB : HenselianFunctionsForCompleteAlgClosed.{u}) (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃) (hb : (b : K) = b₃) :
    ∀ π, IsAdmissiblePoint (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e) π → secondExtensionEval Z b π = fourthExtensionEval Z b₃ π := by
  have hs : ∀ i, ‖Y.u * Y.s' i‖ ≤ 1 := fun i => by
    rw [norm_mul]
    have hu : ‖Y.u‖ ≤ 1 := by
      have := (mem_extensionValuation_integer_iff Z _).1 (pushedVarInteger Z).2
      exact this
    exact mul_le_one₀ hu (norm_nonneg _) ((isGaussPoint_inclusionPoint Z).1 i)
  refine isHenselianFunction_eq_of_eq_at_injective (extensionValuation Z) hB _ _ (isHenselianFunction_secondExtensionEval hB Z b) (isHenselianFunction_fourthExtensionEval hB Z b₃) _
    (HenselSolutions.isAdmissiblePoint_evalPoint (extensionValuation Z) _ le_rfl (inclusionPoint Z) (nnnorm_inclusionPoint Z) _ hs) (evalPoint_radiusVar_mul_letterVar_injective Z) ?_
  rw [secondExtensionEval_evalPoint_radiusVar, fourthExtensionEval_evalPoint_radiusVar, hb]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
