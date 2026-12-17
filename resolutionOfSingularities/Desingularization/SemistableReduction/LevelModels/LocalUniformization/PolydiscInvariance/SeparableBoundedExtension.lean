import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TaylorMapOfAlgebraicIndependent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedOnSomePolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {σ : Type}

theorem constantCoeff_eval₂ (E0 : IntermediateField k Ω) (ρ : E0 →ₐ[k] MvPowerSeries σ Ω)
    (hρ : ∀ x, constantCoeff (ρ x) = (x : Ω)) (P : Polynomial E0) (Z : MvPowerSeries σ Ω) :
    constantCoeff (P.eval₂ (ρ : E0 →+* MvPowerSeries σ Ω) Z) = P.eval₂ (algebraMap E0 Ω) (constantCoeff Z) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  ext x
  simp [hρ]

variable (hWeightedBoundProperties : WeightedBoundProperties vk) (w : SeminormPoint vk Ω) (hR : w.R = ⊤)
include hWeightedBoundProperties hR

theorem exists_bounded_extend_adjoin_of_isSeparable (E0 : IntermediateField k Ω) (ρ : E0 →ₐ[k] MvPowerSeries σ Ω)
    (hρ : ∀ x, constantCoeff (ρ x) = (x : Ω)) (hρb : ∀ x, IsBoundedOnSomePolydisc w (ρ x)) (θ : Ω) (hθ : IsSeparable E0 θ) :
    ∃ ν : (IntermediateField.adjoin E0 {θ}).restrictScalars k →ₐ[k] MvPowerSeries σ Ω,
      (∀ x, constantCoeff (ν x) = (x : Ω)) ∧
      (∀ x (hx : x ∈ E0), ∀ hx1, ν ⟨x, hx1⟩ = ρ ⟨x, hx⟩) ∧ (∀ x, IsBoundedOnSomePolydisc w (ν x)) := by
  set F1 := IntermediateField.adjoin E0 {θ} with hF1
  have hint : IsIntegral E0 θ := hθ.isIntegral
  set G := minpoly E0 θ with hG
  let eqv : AdjoinRoot G ≃ₐ[E0] F1 := IntermediateField.adjoinRootEquivAdjoin E0 hint
  let ρr : E0 →+* MvPowerSeries σ Ω := ρ
  set Gρ := G.map ρr with hGρ
  have hcc : ∀ (P : Polynomial E0) (Z : MvPowerSeries σ Ω),
      constantCoeff ((P.map ρr).eval Z) = Polynomial.aeval (constantCoeff Z) P := by
    intro P Z
    rw [Polynomial.eval_map, constantCoeff_eval₂ E0 ρ hρ, Polynomial.aeval_def]
  have h0 : constantCoeff ((Polynomial.taylor (C θ) Gρ).coeff 0) = 0 := by
    rw [Polynomial.taylor_coeff_zero, hGρ, hcc, constantCoeff_C, hG, minpoly.aeval]
  have hc : constantCoeff ((Polynomial.taylor (C θ) Gρ).coeff 1) ≠ 0 := by
    rw [Polynomial.taylor_coeff_one, hGρ, Polynomial.derivative_map, hcc, constantCoeff_C]
    exact Polynomial.Separable.aeval_derivative_ne_zero hθ (minpoly.aeval E0 θ)
  have hP : ∀ i, IsBoundedOnSomePolydisc w (Gρ.coeff i) := fun i => by rw [hGρ, Polynomial.coeff_map]; exact hρb _
  obtain ⟨r, M, hr, hM, hB⟩ := exists_isBoundedOnPolydisc_taylor_coeff hWeightedBoundProperties w hR Gρ hP θ
  obtain ⟨ε, ρ', δ, hρ', hδ, hε0, hroot, hεb⟩ := exists_eval_C_add_eq_zero_isBoundedOnPolydisc hWeightedBoundProperties w hR Gρ θ hr hM h0 hc hB
  have hfx : G.eval₂ ρr (C θ + ε) = 0 := by rw [← Polynomial.eval_map]; exact hroot
  let ν0 : AdjoinRoot G →+* MvPowerSeries σ Ω := AdjoinRoot.lift ρr (C θ + ε) hfx
  let ν1 : F1 →+* MvPowerSeries σ Ω := ν0.comp (eqv.symm : F1 →+* AdjoinRoot G)
  have hroot1 : eqv (AdjoinRoot.root G) = IntermediateField.AdjoinSimple.gen E0 θ :=
    IntermediateField.adjoinRootEquivAdjoin_apply_root E0 hint
  have hgen1 : eqv.symm (IntermediateField.AdjoinSimple.gen E0 θ) = AdjoinRoot.root G :=
    IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen E0 hint
  have hν0 : ∀ c : E0, ν1 (algebraMap E0 F1 c) = ρ c := by
    intro c
    simp only [ν1, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, ν0,
      AdjoinRoot.lift_of]
    rfl
  have hν1cc : ∀ x : F1, constantCoeff (ν1 x) = (x : Ω) := by
    intro x
    obtain ⟨a, rfl⟩ := eqv.surjective x
    induction a using AdjoinRoot.induction_on with
    | ih p =>
      simp only [ν1, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.symm_apply_apply, ν0, AdjoinRoot.lift_mk]
      rw [constantCoeff_eval₂ E0 ρ hρ]
      have hZ : constantCoeff (C θ + ε : MvPowerSeries σ Ω) = θ := by simp [hε0]
      rw [hZ, ← Polynomial.aeval_def]
      calc Polynomial.aeval θ p
          = Polynomial.aeval (((F1.val).comp eqv.toAlgHom) (AdjoinRoot.root G)) p := by
            have hθ1 : ((F1.val).comp eqv.toAlgHom) (AdjoinRoot.root G) = θ := by
              rw [AlgHom.comp_apply]
              show ((eqv (AdjoinRoot.root G) : F1) : Ω) = θ
              rw [hroot1]; rfl
            rw [hθ1]
        _ = ((F1.val).comp eqv.toAlgHom) (Polynomial.aeval (AdjoinRoot.root G) p) :=
            Polynomial.aeval_algHom_apply _ _ _
        _ = (eqv (AdjoinRoot.mk G p) : Ω) := by rw [AdjoinRoot.aeval_eq]; rfl
  have hν1θ : ν1 (IntermediateField.AdjoinSimple.gen E0 θ) = C θ + ε := by
    show ν0 (eqv.symm (IntermediateField.AdjoinSimple.gen E0 θ)) = _
    rw [hgen1]; exact AdjoinRoot.lift_root hfx
  let r1 : (F1.restrictScalars k) →+* F1 :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let ν : F1.restrictScalars k →ₐ[k] MvPowerSeries σ Ω :=
    { toRingHom := ν1.comp r1
      commutes' := fun a => by
        have : r1 (algebraMap k _ a) = algebraMap E0 F1 (algebraMap k E0 a) := rfl
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.comp_apply, this, hν0, AlgHom.commutes] }
  have hνE0 : ∀ x (hx : x ∈ E0), ∀ hx1, ν ⟨x, hx1⟩ = ρ ⟨x, hx⟩ := by
    intro x hx hx1
    exact hν0 ⟨x, hx⟩
  refine ⟨ν, fun x => hν1cc (r1 x), hνE0, ?_⟩
  refine isBoundedOnSomePolydisc_of_generators hWeightedBoundProperties w hR _ ν (fun x => hν1cc (r1 x)) _
    (IntermediateField.restrictScalars_adjoin k E0 ({θ} : Set Ω)).symm ?_
  rintro x hx (hxE | hxθ)
  · rw [hνE0 x hxE]; exact hρb _
  · rw [Set.mem_singleton_iff] at hxθ
    subst hxθ
    have : ν ⟨x, hx⟩ = ν1 (IntermediateField.AdjoinSimple.gen E0 x) := rfl
    rw [this, hν1θ]
    exact (isBoundedOnSomePolydisc_add_and_sub hWeightedBoundProperties w (isBoundedOnSomePolydisc_C hWeightedBoundProperties w hR x) ⟨ρ', δ, hρ', hεb⟩).1

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedOnSomePolydisc
