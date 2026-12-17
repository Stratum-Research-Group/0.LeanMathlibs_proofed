import Desingularization.LogResolution.HahnFieldEmbeddings.ScaledPointMaps
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def IsGivenByPresentedFunction (Z : GaussExtension Y) (x : extensionField Z) : Prop :=
  ∃ f : (MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) → Ω, Desingularization.LogResolution.PushedBall.IsPresentedFunction (PushedBall.groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer X.e) f ∧
    (∀ j c ϑ, IsSpecialisationAt Z j c ϑ → ϑ x = f (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) (constantsAtRatio Z j c))) ∧ Z.Qb x = f (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) Y.s')

theorem integerInclusion_comp_centerSubringToInteger (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) : (integerInclusion Z).comp (centerSubringToInteger Z Ch) = restrictPoint K.val (centerSubring Ch) :=
  RingHom.ext fun _ => rfl

variable [CompleteSpace Ω] [IsAlgClosed Ω]

section
variable (Z : GaussExtension Y)

theorem isGivenByPresentedFunction_add {x y : extensionField Z} (hx : IsGivenByPresentedFunction Z x) (hy : IsGivenByPresentedFunction Z y) : IsGivenByPresentedFunction Z (x + y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  refine ⟨fun π => f π + g π, ⟨_, IsPresentedFunction.add hf hg⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_add, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_add, hf2, hg2]

theorem isGivenByPresentedFunction_mul {x y : extensionField Z} (hx : IsGivenByPresentedFunction Z x) (hy : IsGivenByPresentedFunction Z y) : IsGivenByPresentedFunction Z (x * y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  refine ⟨fun π => f π * g π, ⟨_, IsPresentedFunction.mul hf hg⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_mul, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_mul, hf2, hg2]

theorem isGivenByPresentedFunction_neg {x : extensionField Z} (hx : IsGivenByPresentedFunction Z x) : IsGivenByPresentedFunction Z (-x) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  refine ⟨fun π => - f π, ⟨_, IsPresentedFunction.neg hf⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_neg, hf1 j c ϑ h]
  · rw [map_neg, hf2]

theorem isGivenByPresentedFunction_of_integer (r : (extensionValuation Z).integer) (hϑ : ∀ j c ϑ, IsSpecialisationAt Z j c ϑ → ϑ (r : extensionField Z) = ((r : extensionField Z) : Ω))
    (hQ : Z.Qb (r : extensionField Z) = ((r : extensionField Z) : Ω)) : IsGivenByPresentedFunction Z (r : extensionField Z) := by
  refine ⟨fun π => π (C r), ⟨_, IsPresentedFunction.const (C r)⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [hϑ j c ϑ h]; show _ = (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) _) (C r); rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl
  · rw [hQ]; show _ = (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) _) (C r); rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl

theorem isGivenByPresentedFunction_zero : IsGivenByPresentedFunction Z 0 := by
  have := isGivenByPresentedFunction_of_integer Z 0 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByPresentedFunction_one : IsGivenByPresentedFunction Z 1 := by
  have := isGivenByPresentedFunction_of_integer Z 1 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByPresentedFunction_variables (i : Fin (Z.m + 1)) : IsGivenByPresentedFunction Z ⟨ChartDynamics.allGaussVars Z i, variables_mem_extensionField Z i⟩ := by
  have hr : (⟨ChartDynamics.allGaussVars Z i, variables_mem_extensionField Z i⟩ : extensionField Z) ∈ (extensionValuation Z).integer :=
    (mem_integer_extensionValuation_iff Z _).2 (by
      have := normValuation_variables_lt_one Z i
      rw [NormedField.valuation_apply] at this
      exact (show ‖ChartDynamics.allGaussVars Z i‖ < 1 by exact_mod_cast this).le)
  refine isGivenByPresentedFunction_of_integer Z ⟨_, hr⟩ (fun j c ϑ h => h.2 i _ rfl) ?_
  show Z.Qb ⟨ChartDynamics.allGaussVars Z i, variables_mem_extensionField Z i⟩ = ChartDynamics.allGaussVars Z i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ (by simp [ChartDynamics.allGaussVars]), Y.Q_u _ rfl]
    simp [ChartDynamics.allGaussVars]
  · rw [Z.Qb_b j _ (by simp [ChartDynamics.allGaussVars])]
    simp [ChartDynamics.allGaussVars]

theorem isGivenByPresentedFunction_of_eq_firstChart (b : centerSubring X.C₁) (x : extensionField Z) (hx : (x : Ω) = ((b : K) : Ω)) : IsGivenByPresentedFunction Z x := by
  refine ⟨secondPointMapAtScaled Z b, isPresentedFunction_secondPointMapAtScaled Z b, fun j c ϑ h => ?_, ?_⟩
  · rw [h.1 (restrictPoint K.val (centerSubring X.C₂)) (fun _ => rfl) b x hx, secondPointMapAtScaled, evalPoint_comp_scaleVarsHom, integerInclusion_comp_centerSubringToInteger]
    have e : (fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u)) =
        fun i => integerInclusion Z (secondScaleDivGaussVariable Z) * constantsAtRatio Z j c i := funext fun i => by
      show ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u) = ((X.ν₂ : K) : Ω) / Y.u * constantsAtRatio Z j c i
      ring
    rw [e]
  · have hx' : ((b : K) : Ω) ∈ adjoinTuple K ![Y.u] := (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2
    let b₃ : centerSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
    rw [Z.Qb_Q ⟨_, hx'⟩ x hx.symm, Y.Q_eq b₃ ⟨_, hx'⟩ rfl]
    have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_integerInclusion_scaledParams Z).1
    rw [secondPointMapAtScaled_eq_fourthPointMapAtScaled Z b b₃ rfl _ hs, fourthPointMapAtScaled, evalPoint_comp_scaleVarsHom,
      integerInclusion_comp_centerSubringToInteger]
    have e : (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) = fun i => integerInclusion Z (fourthScaleDivGaussVariable Z) * Y.s' i :=
      funext fun i => by
        show ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) = ((X.ν₄ : K) : Ω) / Y.u * Y.s' i
        ring
    rw [e]

end

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
