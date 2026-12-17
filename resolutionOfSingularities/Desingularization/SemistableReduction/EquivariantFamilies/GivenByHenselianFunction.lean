import Desingularization.SemistableReduction.EquivariantFamilies.ExtensionFunction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def IsGivenByHenselianFunction (Z : LaterGaussExtension Y) (x : parameterGaussField Z) : Prop :=
  ∃ f : (MvPolynomial (Fin X.e) (restrictedValuation Z).integer →+* Ω) → Ω, Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e) f ∧
    (∀ j c ϑ, IsSpecializationMap Z j c ϑ → ϑ x = f (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) (polynomialConstants Z j c))) ∧ Z.Qb x = f (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) Y.s')

theorem identityPoint_comp_chartSubringToInteger (Z : LaterGaussExtension Y) (Ch : MonomialChart (normValuation Ω) K) : (identityPoint Z).comp (chartSubringToInteger Z Ch) = restrictPoint K.val (chartSubring Ch) :=
  RingHom.ext fun _ => rfl

variable [CompleteSpace Ω] [IsAlgClosed Ω]

section
variable (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (Z : LaterGaussExtension Y)
include hB

theorem isGivenByHenselianFunction_add {x y : parameterGaussField Z} (hx : IsGivenByHenselianFunction Z x) (hy : IsGivenByHenselianFunction Z y) : IsGivenByHenselianFunction Z (x + y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (restrictedValuation Z).integer) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e)
  refine ⟨fun π => f π + g π, ⟨_, (hR.2.1 _ _ _ _ hf hg).1⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_add, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_add, hf2, hg2]

theorem isGivenByHenselianFunction_mul {x y : parameterGaussField Z} (hx : IsGivenByHenselianFunction Z x) (hy : IsGivenByHenselianFunction Z y) : IsGivenByHenselianFunction Z (x * y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (restrictedValuation Z).integer) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e)
  refine ⟨fun π => f π * g π, ⟨_, (hR.2.1 _ _ _ _ hf hg).2.1⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_mul, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_mul, hf2, hg2]

theorem isGivenByHenselianFunction_neg {x : parameterGaussField Z} (hx : IsGivenByHenselianFunction Z x) : IsGivenByHenselianFunction Z (-x) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (restrictedValuation Z).integer) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e)
  refine ⟨fun π => - f π, ⟨_, (hR.2.1 _ _ _ _ hf hf).2.2⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_neg, hf1 j c ϑ h]
  · rw [map_neg, hf2]

theorem isGivenByHenselianFunction_of_integer (r : (restrictedValuation Z).integer) (hϑ : ∀ j c ϑ, IsSpecializationMap Z j c ϑ → ϑ (r : parameterGaussField Z) = ((r : parameterGaussField Z) : Ω))
    (hQ : Z.Qb (r : parameterGaussField Z) = ((r : parameterGaussField Z) : Ω)) : IsGivenByHenselianFunction Z (r : parameterGaussField Z) := by
  have hR := hB.2.1 (MvPolynomial (Fin X.e) (restrictedValuation Z).integer) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e)
  refine ⟨fun π => π (C r), ⟨_, hR.1 (C r)⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [hϑ j c ϑ h]; show _ = (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) _) (C r); rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl
  · rw [hQ]; show _ = (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) _) (C r); rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl

theorem isGivenByHenselianFunction_zero : IsGivenByHenselianFunction Z 0 := by
  have := isGivenByHenselianFunction_of_integer hB Z 0 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByHenselianFunction_one : IsGivenByHenselianFunction Z 1 := by
  have := isGivenByHenselianFunction_of_integer hB Z 1 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByHenselianFunction_variables (i : Fin (Z.m + 1)) : IsGivenByHenselianFunction Z ⟨TowerExtensions.parameterAndGaussVariables Z i, variables_mem_parameterGaussField Z i⟩ := by
  have hr : (⟨TowerExtensions.parameterAndGaussVariables Z i, variables_mem_parameterGaussField Z i⟩ : parameterGaussField Z) ∈ (restrictedValuation Z).integer :=
    (mem_restrictedValuation_integer_iff Z _).2 (by
      have := normValuation_variables_lt_one Z i
      rw [NormedField.valuation_apply] at this
      exact (show ‖TowerExtensions.parameterAndGaussVariables Z i‖ < 1 by exact_mod_cast this).le)
  refine isGivenByHenselianFunction_of_integer hB Z ⟨_, hr⟩ (fun j c ϑ h => h.2 i _ rfl) ?_
  show Z.Qb ⟨TowerExtensions.parameterAndGaussVariables Z i, variables_mem_parameterGaussField Z i⟩ = TowerExtensions.parameterAndGaussVariables Z i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ (by simp [TowerExtensions.parameterAndGaussVariables]), Y.Q_u _ rfl]
    simp [TowerExtensions.parameterAndGaussVariables]
  · rw [Z.Qb_b j _ (by simp [TowerExtensions.parameterAndGaussVariables])]
    simp [TowerExtensions.parameterAndGaussVariables]

theorem isGivenByHenselianFunction_of_firstChart (b : chartSubring X.C₁) (x : parameterGaussField Z) (hx : (x : Ω) = ((b : K) : Ω)) : IsGivenByHenselianFunction Z x := by
  refine ⟨secondExtensionFunction Z b, isHenselianFunction_secondExtensionFunction hB Z b, fun j c ϑ h => ?_, ?_⟩
  · rw [h.1 (restrictPoint K.val (chartSubring X.C₂)) (fun _ => rfl) b x hx, secondExtensionFunction, evalPoint_comp_scaledVariablesHom, identityPoint_comp_chartSubringToInteger]
    have e : (fun i => restrictPoint K.val (chartSubring X.C₂) X.ν₂ * (polynomialConstants Z j c i / Y.u)) =
        fun i => identityPoint Z (secondNormalizerDivParameter Z) * polynomialConstants Z j c i := funext fun i => by
      show ((X.ν₂ : K) : Ω) * (polynomialConstants Z j c i / Y.u) = ((X.ν₂ : K) : Ω) / Y.u * polynomialConstants Z j c i
      ring
    rw [e]
  · have hx' : ((b : K) : Ω) ∈ adjoinTuple K ![Y.u] := (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2
    let b₃ : chartSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
    rw [Z.Qb_Q ⟨_, hx'⟩ x hx.symm, Y.Q_eq b₃ ⟨_, hx'⟩ rfl]
    have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_identityPoint Z).1
    rw [secondExtensionFunction_eq_fourthExtensionFunction hB Z b b₃ rfl _ (Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint (restrictedValuation Z) _ le_rfl (identityPoint Z) (nnnorm_identityPoint Z) _ hs), fourthExtensionFunction, evalPoint_comp_scaledVariablesHom,
      identityPoint_comp_chartSubringToInteger]
    have e : (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) = fun i => identityPoint Z (fourthNormalizerDivParameter Z) * Y.s' i :=
      funext fun i => by
        show ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) = ((X.ν₄ : K) : Ω) / Y.u * Y.s' i
        ring
    rw [e]

end

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
