import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def IsGivenByHenselianFunction (Z : LaterGaussExtension Y) (x : gaussExtensionField Z) : Prop :=
  ∃ f : (MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) → Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e) f ∧
    (∀ j c ϑ, IsSpecialization Z j c ϑ → ϑ x = f (evalPoint (inclusionPoint Z) (evalConstantsAtRatio Z j c))) ∧ Z.Qb x = f (evalPoint (inclusionPoint Z) Y.s')

theorem inclusionPoint_comp_chartSubringToInteger (Z : LaterGaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) : (inclusionPoint Z).comp (chartSubringToInteger Z Ch) = restrictPoint K.val (chartSubring Ch) :=
  RingHom.ext fun _ => rfl

variable [CompleteSpace Ω] [IsAlgClosed Ω]

section
variable (hB : HenselianFunctionsForCompleteAlgClosed.{u}) (Z : LaterGaussExtension Y)
include hB

theorem isGivenByHenselianFunction_add {x y : gaussExtensionField Z} (hx : IsGivenByHenselianFunction Z x) (hy : IsGivenByHenselianFunction Z y) : IsGivenByHenselianFunction Z (x + y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (extensionValuation Z).integer) Ω (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e)
  refine ⟨fun π => f π + g π, ⟨_, (hR.2.1 _ _ _ _ hf hg).1⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_add, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_add, hf2, hg2]

theorem isGivenByHenselianFunction_mul {x y : gaussExtensionField Z} (hx : IsGivenByHenselianFunction Z x) (hy : IsGivenByHenselianFunction Z y) : IsGivenByHenselianFunction Z (x * y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (extensionValuation Z).integer) Ω (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e)
  refine ⟨fun π => f π * g π, ⟨_, (hR.2.1 _ _ _ _ hf hg).2.1⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_mul, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_mul, hf2, hg2]

theorem isGivenByHenselianFunction_neg {x : gaussExtensionField Z} (hx : IsGivenByHenselianFunction Z x) : IsGivenByHenselianFunction Z (-x) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (extensionValuation Z).integer) Ω (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e)
  refine ⟨fun π => - f π, ⟨_, (hR.2.1 _ _ _ _ hf hf).2.2⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_neg, hf1 j c ϑ h]
  · rw [map_neg, hf2]

theorem isGivenByHenselianFunction_integer (r : (extensionValuation Z).integer) (hϑ : ∀ j c ϑ, IsSpecialization Z j c ϑ → ϑ (r : gaussExtensionField Z) = ((r : gaussExtensionField Z) : Ω))
    (hQ : Z.Qb (r : gaussExtensionField Z) = ((r : gaussExtensionField Z) : Ω)) : IsGivenByHenselianFunction Z (r : gaussExtensionField Z) := by
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (extensionValuation Z).integer) Ω (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer X.e)
  refine ⟨fun π => π (C r), ⟨_, hR.1 (C r)⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [hϑ j c ϑ h]; show _ = (evalPoint (inclusionPoint Z) _) (C r); rw [evalPoint, eval₂Hom_C]; rfl
  · rw [hQ]; show _ = (evalPoint (inclusionPoint Z) _) (C r); rw [evalPoint, eval₂Hom_C]; rfl

theorem isGivenByHenselianFunction_zero : IsGivenByHenselianFunction Z 0 := by
  have := isGivenByHenselianFunction_integer hB Z 0 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByHenselianFunction_one : IsGivenByHenselianFunction Z 1 := by
  have := isGivenByHenselianFunction_integer hB Z 1 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByHenselianFunction_variables (i : Fin (Z.m + 1)) : IsGivenByHenselianFunction Z ⟨BallDynamics.allVars Z i, variables_mem_gaussExtensionField Z i⟩ := by
  have hr : (⟨BallDynamics.allVars Z i, variables_mem_gaussExtensionField Z i⟩ : gaussExtensionField Z) ∈ (extensionValuation Z).integer :=
    (mem_extensionValuation_integer_iff Z _).2 (by
      have := normValuation_variables_lt_one Z i
      rw [NormedField.valuation_apply] at this
      exact (show ‖BallDynamics.allVars Z i‖ < 1 by exact_mod_cast this).le)
  refine isGivenByHenselianFunction_integer hB Z ⟨_, hr⟩ (fun j c ϑ h => h.2.2.2 i _ rfl) ?_
  show Z.Qb ⟨BallDynamics.allVars Z i, variables_mem_gaussExtensionField Z i⟩ = BallDynamics.allVars Z i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hu : Y.u ∈ adjoinParams K ![Y.u] := (le_sup_right : _ ≤ adjoinParams K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ (by simp [BallDynamics.allVars]), Y.Q_u _ rfl]
    simp [BallDynamics.allVars]
  · rw [Z.Qb_b j _ (by simp [BallDynamics.allVars])]
    simp [BallDynamics.allVars]

theorem isGivenByHenselianFunction_of_mem_firstChart (b : chartSubring X.C₁) (x : gaussExtensionField Z) (hx : (x : Ω) = ((b : K) : Ω)) : IsGivenByHenselianFunction Z x := by
  refine ⟨secondExtensionEval Z b, isHenselianFunction_secondExtensionEval hB Z b, fun j c ϑ h => ?_, ?_⟩
  · rw [h.2.2.1 (restrictPoint K.val (chartSubring X.C₂)) (fun _ => rfl) b x hx, secondExtensionEval, evalPoint_comp_scaleVarsMap, inclusionPoint_comp_chartSubringToInteger]
    have e : (fun i => restrictPoint K.val (chartSubring X.C₂) X.ν₂ * (evalConstantsAtRatio Z j c i / Y.u)) =
        fun i => inclusionPoint Z (secondScaleDivPushedVar Z) * evalConstantsAtRatio Z j c i := funext fun i => by
      show ((X.ν₂ : K) : Ω) * (evalConstantsAtRatio Z j c i / Y.u) = ((X.ν₂ : K) : Ω) / Y.u * evalConstantsAtRatio Z j c i
      ring
    rw [e]
  · have hx' : ((b : K) : Ω) ∈ adjoinParams K ![Y.u] := (le_sup_left : K ≤ adjoinParams K ![Y.u]) (b : K).2
    let b₃ : chartSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
    rw [Z.Qb_Q ⟨_, hx'⟩ x hx.symm, Y.Q_eq b₃ ⟨_, hx'⟩ rfl]
    have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_inclusionPoint Z).1
    rw [secondExtensionEval_eq_fourthExtensionEval hB Z b b₃ rfl _ (HenselSolutions.isAdmissiblePoint_evalPoint (extensionValuation Z) _ le_rfl (inclusionPoint Z) (nnnorm_inclusionPoint Z) _ hs), fourthExtensionEval, evalPoint_comp_scaleVarsMap,
      inclusionPoint_comp_chartSubringToInteger]
    have e : (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) = fun i => inclusionPoint Z (fourthScaleDivPushedVar Z) * Y.s' i :=
      funext fun i => by
        show ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) = ((X.ν₄ : K) : Ω) / Y.u * Y.s' i
        ring
    rw [e]

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
