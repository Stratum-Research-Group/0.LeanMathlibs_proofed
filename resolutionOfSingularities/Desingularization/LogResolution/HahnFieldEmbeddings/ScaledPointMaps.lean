import Desingularization.LogResolution.HahnFieldEmbeddings.ScaledParameters
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_le_norm_gaussVariable_of_radius_mul_le_one {ν : K} (hν : X.ρ * ‖(ν : Ω)‖₊ ≤ 1) : ‖(ν : Ω)‖ ≤ ‖Y.u‖ := by
  have hu : ‖Y.u‖₊ = Y.ru := by
    have := normValuation_gaussVariable Y
    rwa [NormedField.valuation_apply] at this
  have h : X.ρ * ‖(ν : Ω)‖₊ < X.ρ * Y.ru := lt_of_le_of_lt hν Y.ru_gt
  have h2 : ‖(ν : Ω)‖₊ < Y.ru := lt_of_mul_lt_mul_left h (by positivity)
  rw [← coe_nnnorm, ← coe_nnnorm (Y.u), hu]
  exact_mod_cast h2.le

noncomputable def secondScaleDivGaussVariable (Z : GaussExtension Y) : (extensionValuation Z).integer := divGaussVariable Z (X.ν₂ : K) (norm_le_norm_gaussVariable_of_radius_mul_le_one X.ν_le.1)
noncomputable def fourthScaleDivGaussVariable (Z : GaussExtension Y) : (extensionValuation Z).integer := divGaussVariable Z (X.ν₄ : K) (norm_le_norm_gaussVariable_of_radius_mul_le_one X.ν_le.2.2)

noncomputable def secondPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₁) (π : MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) : Ω :=
  X.T₂ true (π.comp (scaleVarsHom Z X.C₂ X.e (secondScaleDivGaussVariable Z))) b
noncomputable def fourthPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₃) (π : MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) : Ω :=
  X.T₄ (π.comp (scaleVarsHom Z X.C₄ X.e (fourthScaleDivGaussVariable Z))) b

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isPresentedFunction_secondPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₁) : Desingularization.LogResolution.PushedBall.IsPresentedFunction (PushedBall.groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer X.e) (secondPointMapAtScaled Z b) := by
  let b' : centerSubring X.C₂ := ⟨(b : K), (X.h₂ true).le.1.1 b.2⟩
  exact ⟨_, isPresentedFunctionWithResidue_comp_scaleVarsHom Z X.C₂ X.e (secondScaleDivGaussVariable Z) (GroundSubfield.isPresentedFunctionWithResidue_secondChart X true b b' rfl)⟩

theorem isPresentedFunction_fourthPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₃) : Desingularization.LogResolution.PushedBall.IsPresentedFunction (PushedBall.groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer X.e) (fourthPointMapAtScaled Z b) := by
  let b' : centerSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 b.2⟩
  exact ⟨_, isPresentedFunctionWithResidue_comp_scaleVarsHom Z X.C₄ X.e (fourthScaleDivGaussVariable Z) (GroundSubfield.isPresentedFunctionWithResidue_fourthChart X b b' rfl)⟩

theorem isIsometricPoint_val : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) (K.val) := fun f => by
  simp [Desingularization.restrict, NormedField.valuation_apply]

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h0
  have := normValuation_gaussVariable Y
  rw [h0, map_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem secondPointMapAtScaled_evalPoint_gaussVariable_mul (Z : GaussExtension Y) (b : centerSubring X.C₁) :
    secondPointMapAtScaled Z b (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_integerInclusion_scaledParams Z).1
  have h := (X.h₂ true).act K.val Y.s' isIsometricPoint_val hs
  have e1 : (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i).comp (scaleVarsHom Z X.C₂ X.e (secondScaleDivGaussVariable Z)) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun l => K.val (X.ν₂ : K) * Y.s' l := by
    rw [evalPoint_comp_scaleVarsHom]
    congr 1
    funext i
    show ((X.ν₂ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₂ : K) : Ω) * Y.s' i
    field_simp [gaussVariable_ne_zero Y]
  rw [secondPointMapAtScaled, e1, h]
  rfl

theorem fourthPointMapAtScaled_evalPoint_gaussVariable_mul (Z : GaussExtension Y) (b : centerSubring X.C₃) :
    fourthPointMapAtScaled Z b (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_integerInclusion_scaledParams Z).1
  have h := X.h₄.act K.val Y.s' isIsometricPoint_val hs
  have e1 : (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i).comp (scaleVarsHom Z X.C₄ X.e (fourthScaleDivGaussVariable Z)) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun l => K.val (X.ν₄ : K) * Y.s' l := by
    rw [evalPoint_comp_scaleVarsHom]
    congr 1
    funext i
    show ((X.ν₄ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₄ : K) : Ω) * Y.s' i
    field_simp [gaussVariable_ne_zero Y]
  rw [fourthPointMapAtScaled, e1, h]
  rfl

theorem secondPointMapAtScaled_eq_fourthPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hb : (b : K) = b₃) :
    ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) → secondPointMapAtScaled Z b (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) σ) = fourthPointMapAtScaled Z b₃ (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) σ) := by
  intro σ hσ
  obtain ⟨a₁, h1⟩ := isPresentedFunction_secondPointMapAtScaled Z b
  obtain ⟨a₂, h2⟩ := isPresentedFunction_fourthPointMapAtScaled Z b₃
  have hu : ‖Y.u‖₊ = Y.ru := Y.nnnorm_gaussVariable
  have hG := PushedPoint.isGaussTuple_mul (isGaussTuple_scaledParams_extensionField Z) (fun _ => (⟨Y.u, gaussVariable_mem_extensionField Z⟩ : extensionField Z))
  have e1 : (fun i => (1 : Fin X.e → ℝ≥0) i * ‖(((⟨Y.u, gaussVariable_mem_extensionField Z⟩ : extensionField Z) : extensionField Z) : Ω)‖₊) = fun _ => Y.ru := by
    funext i
    simp [hu]
  rw [e1] at hG
  have hG' := PushedPoint.isGaussTupleOver_of_isGaussTuple hG
  have e2 : (fun i => Y.s' i * (((⟨Y.u, gaussVariable_mem_extensionField Z⟩ : extensionField Z) : extensionField Z) : Ω)) = fun i => Y.u * Y.s' i := by
    funext i
    exact mul_comm _ _
  rw [e2] at hG hG'
  have := GroundSubfield.eq_zero_on_fiber_of_eq_zero_at_gaussPoint (v := extensionValuation Z) (isGround_groundIn_extensionValuation Z) ⟨_, IsPresentedFunction.add h1 (IsPresentedFunction.neg h2)⟩ (integerInclusion Z)
    (fun r => (mem_integer_extensionValuation_iff Z _).1 r.2) (fun r hr => by rw [extensionValuation_apply] at hr; exact_mod_cast hr) (extensionField Z).toSubfield
    (fun x => (x : extensionField Z).2) _ Y.ru (by exact_mod_cast Y.ru_pos) (by exact_mod_cast Y.ru_lt.le) hG'
    (fun i => ((GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hG).1 i).le) (by simp only [secondPointMapAtScaled_evalPoint_gaussVariable_mul, fourthPointMapAtScaled_evalPoint_gaussVariable_mul, hb, add_neg_cancel]) σ hσ
  exact add_neg_eq_zero.1 this

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
