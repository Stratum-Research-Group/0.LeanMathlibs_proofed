import Desingularization.LogResolution.AdditivePolynomials.CurveOfLevelDegree
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem map_comp_X_add_C_eq_mul_map_eval {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] (T : κ →+* F) (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsCurveOfLevelDegree S T c) (y : F) :
    c.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C y)) =
      c * c.map (Polynomial.C.comp (Polynomial.evalRingHom y)) := by
  set τ := Polynomial.compRingHom (Polynomial.X + Polynomial.C y) with hτ
  set ε : Polynomial F →+* Polynomial F := Polynomial.C.comp (Polynomial.evalRingHom y) with hε
  have hτC : τ.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [τ]
  have hεC : ε.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [ε]
  have hX := memUnitriangularStabilizer_map_of_comp_C T τ hτC hc.1
  have hY := memUnitriangularStabilizer_map_of_comp_C T ε hεC hc.1
  set X' := c.map τ with hX'
  set Y := c.map ε with hY'
  have uX := hX.1
  have uY := hY.1
  have uc := hc.1.1
  have lX : IsLevelAtLeast S.r X' := isLevelAtLeast_map τ hc.2.2.1
  have lY : IsLevelAtLeast S.r Y := isLevelAtLeast_map ε hc.2.2.1
  have hτf : ∀ f, τ f = Polynomial.taylor y f := by
    intro f; rw [Polynomial.taylor_apply]; rfl
  have hst : MemUnitriangularStabilizer (Polynomial.C.comp T) J (X' * Y⁻¹ * c⁻¹) :=
    memUnitriangularStabilizer_mul _ J (memUnitriangularStabilizer_mul _ J hX (memUnitriangularStabilizer_inv_of_isDomain EB _ _ hY)) (memUnitriangularStabilizer_inv_of_isDomain EB _ _ hc.1)
  have h0 : (X' * Y⁻¹ * c⁻¹).map (fun f => f.coeff 0) = 1 := by
    rw [map_coeff_zero_mul, map_coeff_zero_mul, map_coeff_zero_inv uY, map_coeff_zero_inv uc, hc.2.1, inv_one, mul_one]
    have : X'.map (fun f => f.coeff 0) = Y.map (fun f => f.coeff 0) := by
      ext a l
      simp only [Matrix.map_apply, X', Y, hτf, Polynomial.taylor_coeff_zero, ε, RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.coeff_C_zero]
    rw [this, map_coeff_zero_eq_map_constantCoeff]; exact mul_inv_eq_one_of_isLowerUnitriangular (isLowerUnitriangular_map _ uY)
  have lXY : IsLevelAtLeast S.r (X' * Y⁻¹) := isLevelAtLeast_mul uX (isLowerUnitriangular_inv uY) lX (isLevelAtLeast_inv uY lY)
  have hl : IsLevelAtLeast S.r (X' * Y⁻¹ * c⁻¹) :=
    isLevelAtLeast_mul (isLowerUnitriangular_mul uX (isLowerUnitriangular_inv uY)) (isLowerUnitriangular_inv uc) lXY (isLevelAtLeast_inv uc hc.2.2.1)
  have hdeg : NatDegreeSubdiagonalLE S.r (S.d - 1) (X' * Y⁻¹ * c⁻¹) := by
    intro a l h
    have hrl : (l : ℕ) < a := by have := S.hr; omega
    have he : (X' * Y⁻¹ * c⁻¹) a l = τ (c a l) - ε (c a l) - c a l := by
      rw [mul_apply_eq_add_of_isLevelAtLeast (isLowerUnitriangular_mul uX (isLowerUnitriangular_inv uY)) (isLowerUnitriangular_inv uc) lXY a l hrl h.le,
        mul_apply_eq_add_of_isLevelAtLeast uX (isLowerUnitriangular_inv uY) lX a l hrl h.le, inv_apply_eq_neg_of_isLevelAtLeast uY lY a l hrl h.le,
        inv_apply_eq_neg_of_isLevelAtLeast uc hc.2.2.1 a l hrl h.le]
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
    calc X' * Y⁻¹ = X' * Y⁻¹ * c⁻¹ * c := by rw [mul_assoc (X' * Y⁻¹), inv_mul_eq_one_of_isLowerUnitriangular uc, mul_one]
      _ = c := by rw [he1, one_mul]
  calc X' = X' * Y⁻¹ * Y := by rw [mul_assoc, inv_mul_eq_one_of_isLowerUnitriangular uY, mul_one]
    _ = c * Y := by rw [h1]

theorem isOneParameterSubgroup_of_isCurveOfLevelDegree {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    (EB : ReducedEchelonBasis J) {F : Type u} [Field F] [Infinite F] (T : κ →+* F) (hT : IsSeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsCurveOfLevelDegree S T c) : IsOneParameterSubgroup c := by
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

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
