import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AdmissiblePoints
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem nnnorm_gaussVariable (Y : PushedValuation X) : ‖Y.u‖₊ = Y.ru := by
  have h := Y.gauss.1 (Fin.castAdd _ 0)
  rw [Fin.append_left, Fin.append_left, normValuation_apply] at h
  simpa using h

theorem norm_scaledParams (Y : PushedValuation X) (j : Fin X.e) : ‖Y.s' j‖ = 1 := by
  have h1 : ‖Y.s' j‖₊ = 1 := by
    have := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e j))
    rw [Fin.append_right, Fin.append_right, Fin.append_left] at this
    exact this.trans (Pi.one_apply _)
  rw [← coe_nnnorm, h1]; rfl

theorem nnnorm_div_gaussVariable_le_radius (Y : PushedValuation X) {c : Fin X.e → Ω} (hcn : ∀ i, ‖c i‖ ≤ 1) (i : Fin X.e) : ‖c i / Y.u‖₊ ≤ X.ρ := by
  have hc : ‖c i‖₊ ≤ 1 := by exact_mod_cast hcn i
  rw [nnnorm_div, nnnorm_gaussVariable]
  have hρ : 0 < X.ρ := lt_trans zero_lt_one X.ρ_gt
  calc ‖c i‖₊ / Y.ru ≤ 1 / Y.ru := by gcongr
    _ ≤ X.ρ := by
      rw [div_le_iff₀ Y.ru_pos]; exact Y.ru_gt.le

theorem secondPointMap_eq_fourthPointMap (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hb : (b : K) = b₃) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b =
      X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃ := by
  have hs1 : ∀ i, ‖restrictPoint K.val (centerSubring X.C₄) X.ν₄ * s i‖ ≤ 1 := fun i => by
    have hν : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := X.ν_le.2.2
    have : ‖((X.ν₄ : K) : Ω)‖₊ * ‖s i‖₊ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hs i) (zero_le)).trans (by rw [mul_comm]; exact hν)
    show ‖((X.ν₄ : K) : Ω) * s i‖ ≤ 1
    rw [norm_mul]
    exact_mod_cast this
  exact ChartDynamics.thetaExtensionsCompatible (X := X) hB inferInstance inferInstance inferInstance
    (restrictPoint K.val (centerSubring X.C₄)) ChartDynamics.UnitBallMoves.FourthChartAdmissibility.isAdmissible_span_norm_lt_one_fourthChart (restrictPoint K.val (centerSubring X.C₂))
    (fun b b' h => by simp only [restrictPoint, RingHom.comp_apply, Subring.coe_subtype, h]) s hs hs1 b b₃ hb

theorem val_comp_inclusion_apply {A B : Subalgebra k Ω} (h : A ≤ B) (f : A) :
    B.val.comp (Subalgebra.inclusion h) f = (f : Ω) := rfl

theorem comp_inclusion_apply {A B : Subalgebra k Ω} (h : A ≤ B) (π : B →ₐ[k] Ω) (f : A) :
    π.comp (Subalgebra.inclusion h) f = π ⟨(f : Ω), h f.2⟩ := rfl

theorem restrictToCenterSubring_apply (C : ValuationChart (normValuation Ω) K) {B : Subalgebra k Ω} (h : C.R ≤ B) (π : B →ₐ[k] Ω) (b : centerSubring C) :
    restrictToCenterSubring C h π b = π ⟨((b : K) : Ω), h b.2⟩ := rfl

noncomputable def basePoint (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω :=
  (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_mono (X.h₂ true).le.1.1))

theorem centerSubalgebraAdjoin_first_le_second (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := centerSubalgebraAdjoin_mono (X.h₂ true).le.1.1

theorem basePoint_apply (f : centerSubalgebraSupAdjoin X.C₁ a) : basePoint X f = f := val_comp_inclusion_apply _ f

theorem centerSubring_first_le_third (X : ChartTower p K a FF ℓA) : centerSubring X.C₁ ≤ centerSubring X.C₃ :=
  (ChartDynamics.ChartCompatibility.centerSubring_mono (X.h₂ true).le.1.1).trans (ChartDynamics.ChartCompatibility.centerSubring_mono (X.h₃ true).le.1.1)

theorem letterMove_apply_eq_secondPointMap (π : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (f : centerSubalgebraSupAdjoin X.C₁ a) (b : centerSubring X.C₁) (hf : (f : Ω) = ((b : K) : Ω)) :
    X.mΘ true s (π.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X))) f =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) π) fun i => restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) π X.ν₂ * s i) b := by
  have e := congrArg (fun φ : centerSubring X.C₁ →+* Ω => φ b)
    ((X.mΘ_eq (centerSubalgebraAdjoin_first_le_second X) (centerRing_le_centerSubalgebraAdjoin X.C₁) (centerRing_le_centerSubalgebraAdjoin X.C₂) π hπ).1 true s hs)
  simp only [restrictToCenterSubring_apply] at e
  have ef : f = ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ := Subtype.ext hf
  rw [ef]; exact e

theorem restrictToCenterSubring_val_apply (b : centerSubring X.C₂) : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) (centerSubalgebraSupAdjoin X.C₂ a).val b = restrictPoint K.val (centerSubring X.C₂) b := rfl

theorem basePoint_mem_pointLevel_six (hga : IsGaussTuple (normValuation Ω) K.val a 1) : basePoint X ∈ X.Lev 6 := X.lev_top (centerSubalgebraAdjoin_first_le_second X) _ (isCentredPoint_val_secondChart hga)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
