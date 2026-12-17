import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Module
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
open Matrix Polynomial

section
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem submatrix_mul_eq_add_compl (A B : Matrix ι ι R) (J : Finset ι) {α β : Type*} (f : α → ι) (g : β → ι) :
    (A * B).submatrix f g = A.submatrix f (Subtype.val : J → ι) * B.submatrix Subtype.val g +
      A.submatrix f (Subtype.val : {x // x ∉ J} → ι) * B.submatrix Subtype.val g := by
  ext a b
  simp only [submatrix_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ J) (fun k => A (f a) k * B k (g b))]
  congr 1
  convert rfl

theorem blockSchurComplement_mul_self {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    (P : Matrix κ κ R) (Rm : Matrix κ μ R) (S : Matrix μ κ R) (T : Matrix μ μ R)
    (e1 : P * P + Rm * S = P) (e2 : P * Rm + Rm * T = Rm) (e3 : S * P + T * S = S) (e4 : S * Rm + T * T = T) :
    (P.det • T - S * P.adjugate * Rm) * (P.det • T - S * P.adjugate * Rm) =
      P.det • (P.det • T - S * P.adjugate * Rm) := by
  set h := P.det
  set a := P.adjugate
  have ha1 : a * P = h • 1 := adjugate_mul P
  have ha2 : P * a = h • 1 := mul_adjugate P
  have f1 : Rm * S = P - P * P := eq_sub_of_add_eq' e1
  have f2 : T * S = S - S * P := eq_sub_of_add_eq' e3
  have f3 : Rm * T = Rm - P * Rm := eq_sub_of_add_eq' e2
  have f4 : T * T = T - S * Rm := eq_sub_of_add_eq' e4
  have k1 : S * a * Rm * (S * a * Rm) = h • (S * a * Rm) - (h * h) • (S * Rm) := by
    calc S * a * Rm * (S * a * Rm) = S * a * (Rm * S) * a * Rm := by simp only [Matrix.mul_assoc]
      _ = S * (a * P) * a * Rm - S * (a * P) * (P * a) * Rm := by
        rw [f1]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [ha1, ha2]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have k2 : (h • T) * (S * a * Rm) = h • (S * a * Rm) - (h * h) • (S * Rm) := by
    calc (h • T) * (S * a * Rm) = h • ((T * S) * a * Rm) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = h • (S * a * Rm) - h • (S * (P * a) * Rm) := by
        rw [f2]; simp only [Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
      _ = _ := by
        rw [ha2]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have k3 : (S * a * Rm) * (h • T) = h • (S * a * Rm) - (h * h) • (S * Rm) := by
    calc (S * a * Rm) * (h • T) = h • (S * a * (Rm * T)) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = h • (S * a * Rm) - h • (S * (a * P) * Rm) := by
        rw [f3]; simp only [Matrix.mul_sub, Matrix.mul_assoc, smul_sub]
      _ = _ := by
        rw [ha1]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have k4 : (h • T) * (h • T) = (h * h) • T - (h * h) • (S * Rm) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, f4, smul_smul, smul_sub]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, k1, k2, k3, k4]
  module

end

section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_principal_minor_ne_zero (W : Matrix ι ι K) (hW : W * W = W) (h0 : W ≠ 0) :
    ∃ s : Finset ι, s.Nonempty ∧ (W.submatrix (Subtype.val : s → ι) Subtype.val).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hdet : (1 - W).det = 0 := by
    by_contra hd
    have hz : W * (1 - W) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hW, sub_self]
    have := congrArg (· * (1 - W).adjugate) hz
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.zero_mul, Matrix.mul_smul, Matrix.mul_one] at this
    exact h0 ((smul_eq_zero.mp this).resolve_left hd)
  set p := det (1 + (X : K[X]) • W.map C) with hp
  have hev : ∀ r : K, p.eval r = det (1 + r • W) := by
    intro r
    rw [hp, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hcoeff : ∀ k, 1 ≤ k → p.coeff k = 0 := by
    intro k hk
    rw [hp, coeff_det_one_add_X_smul_eq_sum_minors]
    refine Finset.sum_eq_zero fun s hs => hcon s ?_
    rw [Finset.mem_powersetCard] at hs
    exact Finset.card_pos.mp (by omega)
  have hpC : p = C (p.coeff 0) := by
    ext k
    rcases k with _ | k
    · simp
    · rw [coeff_C, if_neg (by omega), hcoeff _ (by omega)]
  have e0 := hev 0
  have e1 := hev (-1)
  rw [hpC, eval_C] at e0 e1
  rw [zero_smul, add_zero, det_one] at e0
  rw [neg_one_smul, ← sub_eq_add_neg, hdet] at e1
  rw [e0] at e1
  exact one_ne_zero e1

end

section
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

def topLeftBlock (A : Matrix ι ι R) (J : Finset ι) : Matrix J J R := A.submatrix Subtype.val Subtype.val

def topRightBlock (A : Matrix ι ι R) (J : Finset ι) : Matrix J {x // x ∉ J} R := A.submatrix Subtype.val Subtype.val

def bottomLeftBlock (A : Matrix ι ι R) (J : Finset ι) : Matrix {x // x ∉ J} J R := A.submatrix Subtype.val Subtype.val

def bottomRightBlock (A : Matrix ι ι R) (J : Finset ι) : Matrix {x // x ∉ J} {x // x ∉ J} R := A.submatrix Subtype.val Subtype.val

def scaledSchurComplement (A : Matrix ι ι R) (J : Finset ι) : Matrix {x // x ∉ J} {x // x ∉ J} R :=
  (topLeftBlock A J).det • bottomRightBlock A J - bottomLeftBlock A J * (topLeftBlock A J).adjugate * topRightBlock A J

theorem scaledSchurComplement_mul_self (A : Matrix ι ι R) (hA : A * A = A) (J : Finset ι) :
    scaledSchurComplement A J * scaledSchurComplement A J = (topLeftBlock A J).det • scaledSchurComplement A J := by
  have e1 := submatrix_mul_eq_add_compl A A J (Subtype.val : J → ι) (Subtype.val : J → ι)
  have e2 := submatrix_mul_eq_add_compl A A J (Subtype.val : J → ι) (Subtype.val : {x // x ∉ J} → ι)
  have e3 := submatrix_mul_eq_add_compl A A J (Subtype.val : {x // x ∉ J} → ι) (Subtype.val : J → ι)
  have e4 := submatrix_mul_eq_add_compl A A J (Subtype.val : {x // x ∉ J} → ι) (Subtype.val : {x // x ∉ J} → ι)
  rw [hA] at e1 e2 e3 e4
  exact blockSchurComplement_mul_self (topLeftBlock A J) (topRightBlock A J) (bottomLeftBlock A J) (bottomRightBlock A J) e1.symm e2.symm e3.symm e4.symm

theorem map_scaledSchurComplement {R' : Type*} [CommRing R'] (φ : R →+* R') (A : Matrix ι ι R) (J : Finset ι) :
    (scaledSchurComplement A J).map φ = scaledSchurComplement (A.map φ) J := by
  have hP : (topLeftBlock A J).map φ = topLeftBlock (A.map φ) J := rfl
  have hR : (topRightBlock A J).map φ = topRightBlock (A.map φ) J := rfl
  have hS : (bottomLeftBlock A J).map φ = bottomLeftBlock (A.map φ) J := rfl
  have hT : (bottomRightBlock A J).map φ = bottomRightBlock (A.map φ) J := rfl
  have had : (topLeftBlock A J).adjugate.map φ = (topLeftBlock (A.map φ) J).adjugate := by
    rw [← hP]; exact RingHom.map_adjugate φ (topLeftBlock A J)
  have hdet : φ (topLeftBlock A J).det = (topLeftBlock (A.map φ) J).det := by
    rw [← hP]; exact RingHom.map_det φ (topLeftBlock A J)
  unfold scaledSchurComplement
  ext a b
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
  rw [hdet, ← Matrix.map_apply (f := φ), ← Matrix.map_apply (M := bottomLeftBlock A J * (topLeftBlock A J).adjugate * topRightBlock A J) (f := φ),
    Matrix.map_mul, Matrix.map_mul, hR, hS, had, ← hT]

end

section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_union_eq_mul_det_scaledSchurComplement (A : Matrix ι ι K) (J : Finset ι) (hJ : (topLeftBlock A J).det ≠ 0) (I : Finset {x // x ∉ J}) :
    (topLeftBlock A (J ∪ I.map (Function.Embedding.subtype _))).det =
      (topLeftBlock A J).det * (((topLeftBlock A J).det⁻¹ • scaledSchurComplement A J).submatrix (Subtype.val : I → _) Subtype.val).det := by
  set J' := J ∪ I.map (Function.Embedding.subtype _)
  let f : J ⊕ I → J' := Sum.elim (fun j => ⟨j.1, Finset.mem_union_left _ j.2⟩)
    (fun i => ⟨i.1.1, Finset.mem_union_right _ (Finset.mem_map_of_mem _ i.2)⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) hab <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at hab
      · exact congrArg Sum.inl (Subtype.ext hab)
      · exact absurd (hab ▸ a.2) b.1.2
      · exact absurd (hab ▸ b.2) a.1.2
      · exact congrArg Sum.inr (Subtype.ext (Subtype.ext hab))
    · rintro ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
        exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  let e : J ⊕ I ≃ J' := Equiv.ofBijective f hf
  rw [← det_submatrix_equiv_self e]
  let _ : Invertible (topLeftBlock A J) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hJ)
  have hblk : (topLeftBlock A J').submatrix e e = fromBlocks (topLeftBlock A J) ((topRightBlock A J).submatrix id (Subtype.val : I → _))
      ((bottomLeftBlock A J).submatrix Subtype.val id) ((bottomRightBlock A J).submatrix Subtype.val Subtype.val) := by
    ext (a | a) (b | b) <;> rfl
  rw [hblk, det_fromBlocks₁₁]
  congr 2
  rw [invOf_eq_nonsing_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  unfold scaledSchurComplement
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.mul_apply, smul_eq_mul, id,
    mul_sub, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end

section
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_scaledSchurComplement_eq_zero (A : Matrix ι ι K) (hA : A * A = A) :
    ∃ J : Finset ι, (topLeftBlock A J).det ≠ 0 ∧ scaledSchurComplement A J = 0 := by
  classical
  have h0 : (topLeftBlock A ∅).det ≠ 0 := by
    have : IsEmpty {x // x ∈ (∅ : Finset ι)} := ⟨fun x => absurd x.2 (Finset.notMem_empty _)⟩
    rw [Matrix.det_isEmpty]; exact one_ne_zero
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun J : Finset ι => (topLeftBlock A J).det ≠ 0) Finset.card ⟨∅, by simpa using h0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ hmax
  refine ⟨J, hJ, ?_⟩
  by_contra hW
  set h := (topLeftBlock A J).det with hh
  set W := h⁻¹ • scaledSchurComplement A J with hWdef
  have hWi : W * W = W := by
    rw [hWdef, Matrix.smul_mul, Matrix.mul_smul, scaledSchurComplement_mul_self A hA J, ← hh, smul_smul, smul_smul]
    congr 1
    field_simp
  have hW0 : W ≠ 0 := by
    intro hz
    rw [hWdef, smul_eq_zero] at hz
    exact hz.elim (inv_ne_zero hJ) hW
  obtain ⟨I, hIne, hIdet⟩ := exists_principal_minor_ne_zero W hWi hW0
  have hdisj : Disjoint J (I.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  have hcard : J.card < (J ∪ I.map (Function.Embedding.subtype _)).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have := hIne.card_pos
    omega
  have hdet : (topLeftBlock A (J ∪ I.map (Function.Embedding.subtype _))).det ≠ 0 := by
    rw [det_union_eq_mul_det_scaledSchurComplement A J hJ I]
    exact mul_ne_zero hJ hIdet
  have := hmax _ hdet
  omega

end

section
variable {D : Type*} [CommRing D] [IsDomain D] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_det_not_mem_and_scaledSchurComplement_eq_zero (A : Matrix ι ι D) (hA : A * A = A) (Q : Ideal D) [Q.IsPrime] :
    ∃ J : Finset ι, (topLeftBlock A J).det ∉ Q ∧ scaledSchurComplement A J = 0 := by
  let φ : D →+* FractionRing (D ⧸ Q) := (algebraMap (D ⧸ Q) (FractionRing (D ⧸ Q))).comp (Ideal.Quotient.mk Q)
  have hker : ∀ x, φ x = 0 ↔ x ∈ Q := by
    intro x
    simp only [φ, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (D ⧸ Q) (FractionRing (D ⧸ Q))),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨J, hJ, hW⟩ := exists_scaledSchurComplement_eq_zero (A.map φ) (by rw [← Matrix.map_mul, hA])
  have hJQ : (topLeftBlock A J).det ∉ Q := by
    intro hmem
    apply hJ
    rw [show topLeftBlock (A.map φ) J = (topLeftBlock A J).map φ from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hker _).2 hmem
  refine ⟨J, hJQ, ?_⟩
  set h := (topLeftBlock A J).det with hh
  set W := scaledSchurComplement A J with hWdef
  have hWQ : ∀ a b, W a b ∈ Q := by
    intro a b
    rw [← hker]
    have := congrFun (congrFun (map_scaledSchurComplement φ A J) a) b
    rw [hW, Matrix.map_apply] at this
    exact this
  have hz : W * (h • 1 - W) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hWdef, scaledSchurComplement_mul_self A hA J, ← hh, sub_self]
  have hdet : (h • (1 : Matrix {x // x ∉ J} {x // x ∉ J} D) - W).det ∉ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    have hm : (Ideal.Quotient.mk Q).mapMatrix (h • (1 : Matrix {x // x ∉ J} {x // x ∉ J} D) - W) =
        (Ideal.Quotient.mk Q h) • (1 : Matrix {x // x ∉ J} {x // x ∉ J} (D ⧸ Q)) := by
      ext a b
      have := Ideal.Quotient.eq_zero_iff_mem.2 (hWQ a b)
      by_cases hab : a = b
      · subst hab; simp [this]
      · simp [hab, this]
    rw [hm, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hJQ)
  have h2 := congrArg (· * (h • (1 : Matrix {x // x ∉ J} {x // x ∉ J} D) - W).adjugate) hz
  simp only [Matrix.mul_assoc, mul_adjugate, Matrix.zero_mul, Matrix.mul_smul, Matrix.mul_one] at h2
  exact (smul_eq_zero.mp h2).resolve_left (fun h0 => hdet (h0 ▸ Q.zero_mem))

theorem exists_det_not_mem_and_det_mul_col_eq_sum (A : Matrix ι ι D) (hA : A * A = A) (Q : Ideal D) [Q.IsPrime] :
    ∃ J : Finset ι, (topLeftBlock A J).det ∉ Q ∧
      ∀ i, i ∉ J → ∃ c : J → D, ∀ l, (topLeftBlock A J).det * A l i = ∑ j : J, c j * A l j := by
  obtain ⟨J, hJ, hW⟩ := exists_det_not_mem_and_scaledSchurComplement_eq_zero A hA Q
  refine ⟨J, hJ, fun i hi => ⟨fun j => ((topLeftBlock A J).adjugate * topRightBlock A J) j ⟨i, hi⟩, fun l => ?_⟩⟩
  by_cases hl : l ∈ J
  · have key : topLeftBlock A J * ((topLeftBlock A J).adjugate * topRightBlock A J) = (topLeftBlock A J).det • topRightBlock A J := by
      rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    have := congrFun (congrFun key ⟨l, hl⟩) ⟨i, hi⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [show A l i = topRightBlock A J ⟨l, hl⟩ ⟨i, hi⟩ from rfl, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have key : (topLeftBlock A J).det • bottomRightBlock A J = bottomLeftBlock A J * ((topLeftBlock A J).adjugate * topRightBlock A J) := by
      rw [← Matrix.mul_assoc]; exact sub_eq_zero.mp hW
    have := congrFun (congrFun key ⟨l, hl⟩) ⟨i, hi⟩
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [show A l i = bottomRightBlock A J ⟨l, hl⟩ ⟨i, hi⟩ from rfl, this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
