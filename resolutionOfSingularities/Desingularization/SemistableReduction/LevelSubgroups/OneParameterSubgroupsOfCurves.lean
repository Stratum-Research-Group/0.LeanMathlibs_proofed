import Desingularization.SemistableReduction.LevelSubgroups.BoundedLevelCurves
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem map_comp_X_add_C_eq_mul_map_eval {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] (T : κ →+* F) (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsBoundedLevelCurve S T c) (y : F) :
    c.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C y)) =
      c * c.map (Polynomial.C.comp (Polynomial.evalRingHom y)) := by
  set τ := Polynomial.compRingHom (Polynomial.X + Polynomial.C y) with hτ
  set ε : Polynomial F →+* Polynomial F := Polynomial.C.comp (Polynomial.evalRingHom y) with hε
  have hτC : τ.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [τ]
  have hεC : ε.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [ε]
  have hX := stabilizesSpan_map_of_comp_C T τ hτC hc.1
  have hY := stabilizesSpan_map_of_comp_C T ε hεC hc.1
  set X' := c.map τ with hX'
  set Y := c.map ε with hY'
  have uX := hX.1
  have uY := hY.1
  have uc := hc.1.1
  have lX : HasLevelAtLeast S.r X' := hasLevelAtLeast_map τ hc.2.2.1
  have lY : HasLevelAtLeast S.r Y := hasLevelAtLeast_map ε hc.2.2.1
  have hτf : ∀ f, τ f = Polynomial.taylor y f := by
    intro f; rw [Polynomial.taylor_apply]; rfl
  have hst : StabilizesSpan (Polynomial.C.comp T) J (X' * Y⁻¹ * c⁻¹) :=
    stabilizesSpan_mul _ J (stabilizesSpan_mul _ J hX (stabilizesSpan_inv_of_isDomain EB _ _ hY)) (stabilizesSpan_inv_of_isDomain EB _ _ hc.1)
  have h0 : (X' * Y⁻¹ * c⁻¹).map (fun f => f.coeff 0) = 1 := by
    rw [map_coeff_zero_mul, map_coeff_zero_mul, map_coeff_zero_inv uY, map_coeff_zero_inv uc, hc.2.1, inv_one, mul_one]
    have : X'.map (fun f => f.coeff 0) = Y.map (fun f => f.coeff 0) := by
      ext a l
      simp only [Matrix.map_apply, X', Y, hτf, Polynomial.taylor_coeff_zero, ε, RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.coeff_C_zero]
    rw [this, map_coeff_zero_eq_map_constantCoeff]; exact mul_inv_eq_one_of_isUnitriangular (isUnitriangular_map _ uY)
  have lXY : HasLevelAtLeast S.r (X' * Y⁻¹) := hasLevelAtLeast_mul uX (isUnitriangular_inv uY) lX (hasLevelAtLeast_inv uY lY)
  have hl : HasLevelAtLeast S.r (X' * Y⁻¹ * c⁻¹) :=
    hasLevelAtLeast_mul (isUnitriangular_mul uX (isUnitriangular_inv uY)) (isUnitriangular_inv uc) lXY (hasLevelAtLeast_inv uc hc.2.2.1)
  have hdeg : SubdiagonalNatDegreeLE S.r (S.d - 1) (X' * Y⁻¹ * c⁻¹) := by
    intro a l h
    have hrl : (l : ℕ) < a := by have := S.hr; omega
    have he : (X' * Y⁻¹ * c⁻¹) a l = τ (c a l) - ε (c a l) - c a l := by
      rw [mul_apply_eq_add_of_hasLevelAtLeast (isUnitriangular_mul uX (isUnitriangular_inv uY)) (isUnitriangular_inv uc) lXY a l hrl h.le,
        mul_apply_eq_add_of_hasLevelAtLeast uX (isUnitriangular_inv uY) lX a l hrl h.le, inv_apply_eq_neg_of_hasLevelAtLeast uY lY a l hrl h.le,
        inv_apply_eq_neg_of_hasLevelAtLeast uc hc.2.2.1 a l hrl h.le]
      simp only [X', Y, Matrix.map_apply]; ring
    rw [he]
    have hf := hc.2.2.2 a l h
    have hεd : (ε (c a l)).natDegree = 0 := by simp [ε]
    apply natDegree_le_pred_of_coeff_eq_zero
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ (by omega))) hf)
      rw [hτf, Polynomial.natDegree_taylor]; exact hf
    · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hτf, taylor_coeff_of_natDegree_le _ _ hf]
      have : (ε (c a l)).coeff S.d = 0 := by
        simp only [ε, RingHom.comp_apply, Polynomial.coeff_C]
        rw [if_neg (by have := S.hd; omega)]
      rw [this]; ring
  have he1 := S.G2 F T hT _ hst h0 hl hdeg
  have h1 : X' * Y⁻¹ = c := by
    calc X' * Y⁻¹ = X' * Y⁻¹ * c⁻¹ * c := by rw [mul_assoc (X' * Y⁻¹), inv_mul_eq_one_of_isUnitriangular uc, mul_one]
      _ = c := by rw [he1, one_mul]
  calc X' = X' * Y⁻¹ * Y := by rw [mul_assoc, inv_mul_eq_one_of_isUnitriangular uY, mul_one]
    _ = c * Y := by rw [h1]

theorem isOneParameterSubgroup_of_isBoundedLevelCurve {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] [Infinite F] (T : κ →+* F) (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsBoundedLevelCurve S T c) : IsOneParameterSubgroup c := by
  refine ⟨hc.2.1, fun i j => ?_⟩
  ext a l
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have hPQ : Polynomial.hasseDeriv i (c a l) = ∑ b, Polynomial.C ((c a b).coeff i) * c b l := by
    apply Polynomial.funext; intro y
    have := congrArg (fun M => (M a l).coeff i) (map_comp_X_add_C_eq_mul_map_eval S EB T hT hc y)
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.coe_compRingHom_apply,
      ← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.finsetSum_coeff,
      RingHom.comp_apply, Polynomial.coeff_mul_C, Polynomial.coe_evalRingHom] at this
    rw [this, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have := congrArg (fun P => P.coeff j) hPQ
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at this
  rw [add_comm j i] at this
  exact this.symm

end Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
