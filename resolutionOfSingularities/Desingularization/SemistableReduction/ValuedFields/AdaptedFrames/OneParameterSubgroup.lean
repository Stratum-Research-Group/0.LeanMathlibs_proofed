import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ConstantMaps
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction

variable {m : ℕ}

theorem shift_eq {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : ReductionData p J)
    (EB : ExtensionBound J) {F : Type u} [Field F] (T : κ →+* F) (hT : SeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsInDomain S T c) (y : F) :
    c.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C y)) =
      c * c.map (Polynomial.C.comp (Polynomial.evalRingHom y)) := by
  set τ := Polynomial.compRingHom (Polynomial.X + Polynomial.C y) with hτ
  set ε : Polynomial F →+* Polynomial F := Polynomial.C.comp (Polynomial.evalRingHom y) with hε
  have hτC : τ.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [τ]
  have hεC : ε.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => by simp [ε]
  have hX := C_invariant_of_mem_stabilizer T τ hτC hc.1
  have hY := C_invariant_of_mem_stabilizer T ε hεC hc.1
  set X' := c.map τ with hX'
  set Y := c.map ε with hY'
  have uX := hX.1
  have uY := hY.1
  have uc := hc.1.1
  have lX : level S.r X' := level_map τ hc.2.2.1
  have lY : level S.r Y := level_map ε hc.2.2.1
  have hτf : ∀ f, τ f = Polynomial.taylor y f := by
    intro f; rw [Polynomial.taylor_apply]; rfl
  have hst : Stabilizer (Polynomial.C.comp T) J (X' * Y⁻¹ * c⁻¹) :=
    mul_mem_stabilizer _ J (mul_mem_stabilizer _ J hX (inv_mem_stabilizer EB _ _ hY)) (inv_mem_stabilizer EB _ _ hc.1)
  have h0 : (X' * Y⁻¹ * c⁻¹).map (fun f => f.coeff 0) = 1 := by
    rw [constantMap_mul, constantMap_mul, constantMap_inv uY, constantMap_inv uc, hc.2.1, inv_one, mul_one]
    have : X'.map (fun f => f.coeff 0) = Y.map (fun f => f.coeff 0) := by
      ext a l
      simp only [Matrix.map_apply, X', Y, hτf, Polynomial.taylor_coeff_zero, ε, RingHom.comp_apply,
        Polynomial.coe_evalRingHom, Polynomial.coeff_C_zero]
    rw [this, constantMap_eq]; exact isUpperTriangular_mul_inv (isUpperTriangular_map _ uY)
  have lXY : level S.r (X' * Y⁻¹) := level_mul uX (isUpperTriangular_inv uY) lX (level_inv uY lY)
  have hl : level S.r (X' * Y⁻¹ * c⁻¹) :=
    level_mul (isUpperTriangular_mul uX (isUpperTriangular_inv uY)) (isUpperTriangular_inv uc) lXY (level_inv uc hc.2.2.1)
  have hdeg : relativeLevel S.r (S.d - 1) (X' * Y⁻¹ * c⁻¹) := by
    intro a l h
    have hrl : (l : ℕ) < a := by have := S.hr; omega
    have he : (X' * Y⁻¹ * c⁻¹) a l = τ (c a l) - ε (c a l) - c a l := by
      rw [level_mul_apply (isUpperTriangular_mul uX (isUpperTriangular_inv uY)) (isUpperTriangular_inv uc) lXY a l hrl h.le,
        level_mul_apply uX (isUpperTriangular_inv uY) lX a l hrl h.le, level_inv_apply uY lY a l hrl h.le,
        level_inv_apply uc hc.2.2.1 a l hrl h.le]
      simp only [X', Y, Matrix.map_apply]; ring
    rw [he]
    have hf := hc.2.2.2 a l h
    have hεd : (ε (c a l)).natDegree = 0 := by simp [ε]
    apply natDegree_eq_pred
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ (by omega))) hf)
      rw [hτf, Polynomial.natDegree_taylor]; exact hf
    · rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hτf, taylor_coeff_natDegree _ _ hf]
      have : (ε (c a l)).coeff S.d = 0 := by
        simp only [ε, RingHom.comp_apply, Polynomial.coeff_C]
        rw [if_neg (by have := S.hd; omega)]
      rw [this]; ring
  have he1 := S.G2 F T hT _ hst h0 hl hdeg
  have h1 : X' * Y⁻¹ = c := by
    calc X' * Y⁻¹ = X' * Y⁻¹ * c⁻¹ * c := by rw [mul_assoc (X' * Y⁻¹), isUpperTriangular_inv_mul uc, mul_one]
      _ = c := by rw [he1, one_mul]
  calc X' = X' * Y⁻¹ * Y := by rw [mul_assoc, isUpperTriangular_inv_mul uY, mul_one]
    _ = c * Y := by rw [h1]

theorem oneParameterSubgroup_mem {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : ReductionData p J)
    (EB : ExtensionBound J) {F : Type u} [Field F] [Infinite F] (T : κ →+* F) (hT : SeparableHom p T)
    {c : Matrix (Fin m) (Fin m) (Polynomial F)} (hc : IsInDomain S T c) : OneParameterFamily c := by
  refine ⟨hc.2.1, fun i j => ?_⟩
  ext a l
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have hPQ : Polynomial.hasseDeriv i (c a l) = ∑ b, Polynomial.C ((c a b).coeff i) * c b l := by
    apply Polynomial.funext; intro y
    have := congrArg (fun M => (M a l).coeff i) (shift_eq S EB T hT hc y)
    simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.coe_compRingHom_apply,
      ← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.finsetSum_coeff,
      RingHom.comp_apply, Polynomial.coeff_mul_C, Polynomial.coe_evalRingHom] at this
    rw [this, Polynomial.eval_finsetSum]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have := congrArg (fun P => P.coeff j) hPQ
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at this
  rw [add_comm j i] at this
  exact this.symm

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
