import Desingularization.SemistableReduction.EquivariantFamilies.IdentityPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_le_norm_parameter_of_radius_mul_le_one {ν : K} (hν : X.ρ * ‖(ν : Ω)‖₊ ≤ 1) : ‖(ν : Ω)‖ ≤ ‖Y.u‖ := by
  have hu : ‖Y.u‖₊ = Y.ru := by have := normValuation_parameter Y; rwa [NormedField.valuation_apply] at this
  have h : X.ρ * ‖(ν : Ω)‖₊ < X.ρ * Y.ru := lt_of_le_of_lt hν Y.ru_gt
  have h2 : ‖(ν : Ω)‖₊ < Y.ru := lt_of_mul_lt_mul_left h (by positivity)
  rw [← coe_nnnorm, ← coe_nnnorm (Y.u), hu]; exact_mod_cast h2.le

noncomputable def secondNormalizerDivParameter (Z : LaterGaussExtension Y) : (restrictedValuation Z).integer := divParameterInteger Z (X.ν₂ : K) (norm_le_norm_parameter_of_radius_mul_le_one X.ν_le.1)
noncomputable def fourthNormalizerDivParameter (Z : LaterGaussExtension Y) : (restrictedValuation Z).integer := divParameterInteger Z (X.ν₄ : K) (norm_le_norm_parameter_of_radius_mul_le_one X.ν_le.2.2)

noncomputable def secondExtensionFunction (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) (π : MvPolynomial (Fin X.e) (restrictedValuation Z).integer →+* Ω) : Ω :=
  X.T₂ true (π.comp (scaledVariablesHom Z X.C₂ X.e (secondNormalizerDivParameter Z))) b

noncomputable def fourthExtensionFunction (Z : LaterGaussExtension Y) (b : chartSubring X.C₃) (π : MvPolynomial (Fin X.e) (restrictedValuation Z).integer →+* Ω) : Ω :=
  X.T₄ (π.comp (scaledVariablesHom Z X.C₄ X.e (fourthNormalizerDivParameter Z))) b

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isHenselianFunction_secondExtensionFunction (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e) (secondExtensionFunction Z b) := by
  let b' : chartSubring X.C₂ := ⟨(b : K), (X.h₂ true).le.1.1 b.2⟩
  exact ⟨_, isHenselianFunctionWithResidue_comp hB _ _ _ (maximalIdealMvPolynomial_le_comap_scaledVariablesHom Z X.C₂ X.e (secondNormalizerDivParameter Z)) _ _ ((X.h₂ true).hf b b' rfl)⟩

theorem isHenselianFunction_fourthExtensionFunction (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (Z : LaterGaussExtension Y) (b : chartSubring X.C₃) : Desingularization.HenselianFunctions.IsHenselianFunction (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e) (fourthExtensionFunction Z b) := by
  let b' : chartSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 b.2⟩
  exact ⟨_, isHenselianFunctionWithResidue_comp hB _ _ _ (maximalIdealMvPolynomial_le_comap_scaledVariablesHom Z X.C₄ X.e (fourthNormalizerDivParameter Z)) _ _ (X.h₄.hf b b' rfl)⟩

theorem isPointOverValuation_val : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) (K.val) := fun f => by
  simp [Desingularization.restrict, NormedField.valuation_apply]

theorem parameter_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := by
  intro h0; have := normValuation_parameter Y; rw [h0, map_zero] at this; exact (ne_of_lt Y.ru_pos) this

theorem secondExtensionFunction_apply_evalPoint (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) :
    secondExtensionFunction Z b (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_identityPoint Z).1
  have h := (X.h₂ true).act K.val Y.s' isPointOverValuation_val hs
  have e1 : (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) fun i => Y.u * Y.s' i).comp (scaledVariablesHom Z X.C₂ X.e (secondNormalizerDivParameter Z)) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun l => K.val (X.ν₂ : K) * Y.s' l := by
    rw [evalPoint_comp_scaledVariablesHom]
    congr 1
    funext i
    show ((X.ν₂ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₂ : K) : Ω) * Y.s' i
    field_simp [parameter_ne_zero Y]
  rw [secondExtensionFunction, e1, h]
  rfl

theorem fourthExtensionFunction_apply_evalPoint (Z : LaterGaussExtension Y) (b : chartSubring X.C₃) :
    fourthExtensionFunction Z b (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_identityPoint Z).1
  have h := X.h₄.act K.val Y.s' isPointOverValuation_val hs
  have e1 : (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) fun i => Y.u * Y.s' i).comp (scaledVariablesHom Z X.C₄ X.e (fourthNormalizerDivParameter Z)) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun l => K.val (X.ν₄ : K) * Y.s' l := by
    rw [evalPoint_comp_scaledVariablesHom]
    congr 1
    funext i
    show ((X.ν₄ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₄ : K) : Ω) * Y.s' i
    field_simp [parameter_ne_zero Y]
  rw [fourthExtensionFunction, e1, h]
  rfl

theorem secondExtensionFunction_eq_fourthExtensionFunction (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) (Z : LaterGaussExtension Y) (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃) (hb : (b : K) = b₃) :
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer X.e) π → secondExtensionFunction Z b π = fourthExtensionFunction Z b₃ π := by
  have hs : ∀ i, ‖Y.u * Y.s' i‖ ≤ 1 := fun i => by
    rw [norm_mul]
    have hu : ‖Y.u‖ ≤ 1 := by
      have := (mem_restrictedValuation_integer_iff Z _).1 (parameterInteger Z).2; exact this
    exact mul_le_one₀ hu (norm_nonneg _) ((isGaussPoint_identityPoint Z).1 i)
  refine isHenselianFunction_ext_of_injective (restrictedValuation Z) hB _ _ (isHenselianFunction_secondExtensionFunction hB Z b) (isHenselianFunction_fourthExtensionFunction hB Z b₃) _
    (Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint (restrictedValuation Z) _ le_rfl (identityPoint Z) (nnnorm_identityPoint Z) _ hs) (evalPoint_parameter_mul_pushVariables_injective Z) ?_
  rw [secondExtensionFunction_apply_evalPoint, fourthExtensionFunction_apply_evalPoint, hb]

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
