import Foliation.Curves.Local.NormalModule.LieDerivativeConnection

namespace Foliation.Curves.Local.NormalModule

noncomputable section

open Finset Matrix
open Foliation.Curves.Local.Derivations

theorem det_sub_one_mem_of_forall_sub_one_mem {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Ideal R)
    (M : Matrix ι ι R) (h : ∀ i j, M i j - (1 : Matrix ι ι R) i j ∈ I) : M.det - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det]
  have hM : (Ideal.Quotient.mk I).mapMatrix M = (Ideal.Quotient.mk I).mapMatrix 1 := by
    ext i j
    exact Ideal.Quotient.eq.2 (h i j)
  rw [hM, _root_.map_one, Matrix.det_one, _root_.map_one]

section A
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (Ω) in

def normLeOneSubring : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (_root_.max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

variable (Ω) in

def normLtOneIdeal : Ideal (Foliation.Curves.Local.NormalModule.normLeOneSubring Ω) where
  carrier := {x | ‖(x : Ω)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [smul_eq_mul, Set.mem_ofPred_eq, Subring.coe_mul, norm_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx

theorem norm_det_one_add_eq_one_and_norm_inv_le_one {eps : Matrix ι ι Ω} (h : 0 < Foliation.Curves.Local.NormalModule.minEntryVal eps) :
    ‖(1 + eps).det‖ = 1 ∧ ∀ i j, ‖(1 + eps)⁻¹ i j‖ ≤ 1 := by
  have he : ∀ i j, ‖eps i j‖ < 1 := fun i j =>
    Foliation.Curves.Local.NormalModule.zero_lt_nu_iff.1 (lt_of_lt_of_le h (Foliation.Curves.Local.NormalModule.minEntryVal_le eps i j))
  have hone : ∀ i j, ‖(1 : Matrix ι ι Ω) i j‖ ≤ 1 := by
    intro i j; rw [Matrix.one_apply]; split_ifs <;> simp
  have hA : ∀ i j, ‖(1 + eps) i j‖ ≤ 1 := fun i j =>
    le_trans (IsUltrametricDist.norm_add_le_max _ _) (_root_.max_le (hone i j) (he i j).le)
  let M : Matrix ι ι (Foliation.Curves.Local.NormalModule.normLeOneSubring Ω) := fun i j => ⟨(1 + eps) i j, hA i j⟩
  have hM : (Foliation.Curves.Local.NormalModule.normLeOneSubring Ω).subtype.mapMatrix M = 1 + eps := by ext i j; rfl
  have hdet : M.det - 1 ∈ Foliation.Curves.Local.NormalModule.normLtOneIdeal Ω := by
    apply Foliation.Curves.Local.NormalModule.det_sub_one_mem_of_forall_sub_one_mem
    intro i j
    show ‖((M i j - (1 : Matrix ι ι (Foliation.Curves.Local.NormalModule.normLeOneSubring Ω)) i j : Foliation.Curves.Local.NormalModule.normLeOneSubring Ω) : Ω)‖ < 1
    have : ((M i j - (1 : Matrix ι ι (Foliation.Curves.Local.NormalModule.normLeOneSubring Ω)) i j : Foliation.Curves.Local.NormalModule.normLeOneSubring Ω) : Ω) = eps i j := by
      rw [AddSubgroupClass.coe_sub]
      simp only [M, Matrix.add_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [this]; exact he i j
  have hdetO : (1 + eps).det = ((M.det : Foliation.Curves.Local.NormalModule.normLeOneSubring Ω) : Ω) := by
    rw [← hM, ← RingHom.map_det]; rfl
  have hn1 : ‖(1 + eps).det‖ = 1 := by
    have hlt : ‖(1 + eps).det - 1‖ < 1 := by
      have h' : ‖((M.det - 1 : Foliation.Curves.Local.NormalModule.normLeOneSubring Ω) : Ω)‖ < 1 := hdet
      rw [hdetO]; simpa using h'
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 + eps).det - 1) (y := 1)
      (by rw [norm_one]; exact hlt.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hlt.le] at this
    exact this
  refine ⟨hn1, fun i j => ?_⟩
  have hadj : (1 + eps).adjugate = (Foliation.Curves.Local.NormalModule.normLeOneSubring Ω).subtype.mapMatrix M.adjugate := by
    rw [RingHom.map_adjugate, hM]
  rw [Matrix.inv_def, hadj, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hn1,
    inv_one, _root_.one_mul]
  exact (M.adjugate i j).2

theorem isUnit_det_one_add {eps : Matrix ι ι Ω} (h : 0 < Foliation.Curves.Local.NormalModule.minEntryVal eps) : IsUnit (1 + eps).det := by
  have := (Foliation.Curves.Local.NormalModule.norm_det_one_add_eq_one_and_norm_inv_le_one h).1
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem minEntryVal_inv_one_add_nonneg {eps : Matrix ι ι Ω} (h : 0 < Foliation.Curves.Local.NormalModule.minEntryVal eps) :
    0 ≤ Foliation.Curves.Local.NormalModule.minEntryVal (1 + eps)⁻¹ :=
  Foliation.Curves.Local.NormalModule.le_minEntryVal_iff.2 fun i j => Foliation.Curves.Local.NormalModule.zero_le_nu_iff.2 ((Foliation.Curves.Local.NormalModule.norm_det_one_add_eq_one_and_norm_inv_le_one h).2 i j)

theorem minEntryVal_le_minEntryVal_inv_one_add_sub_one {eps : Matrix ι ι Ω} (h : 0 < Foliation.Curves.Local.NormalModule.minEntryVal eps) :
    Foliation.Curves.Local.NormalModule.minEntryVal eps ≤ Foliation.Curves.Local.NormalModule.minEntryVal ((1 + eps)⁻¹ - 1) := by
  have hinv : (1 + eps)⁻¹ * (1 + eps) = 1 := Matrix.nonsing_inv_mul _ (Foliation.Curves.Local.NormalModule.isUnit_det_one_add h)
  have he : (1 + eps)⁻¹ - 1 = -((1 + eps)⁻¹ * eps) := by
    calc (1 + eps)⁻¹ - 1 = (1 + eps)⁻¹ - (1 + eps)⁻¹ * (1 + eps) := by rw [hinv]
      _ = -((1 + eps)⁻¹ * eps) := by noncomm_ring
  rw [he, Foliation.Curves.Local.NormalModule.minEntryVal_neg]
  calc Foliation.Curves.Local.NormalModule.minEntryVal eps = 0 + Foliation.Curves.Local.NormalModule.minEntryVal eps := (zero_add _).symm
    _ ≤ Foliation.Curves.Local.NormalModule.minEntryVal (1 + eps)⁻¹ + Foliation.Curves.Local.NormalModule.minEntryVal eps := add_le_add (Foliation.Curves.Local.NormalModule.minEntryVal_inv_one_add_nonneg h) le_rfl
    _ ≤ _ := Foliation.Curves.Local.NormalModule.minEntryVal_add_le_minEntryVal_mul _ _

end A

section BC
variable {k KK MM : Type*} [Field k] [Field KK] [Algebra k KK] [AddCommGroup MM] [Module KK MM]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem connection_matAct (Dhat : Derivation k KK KK) (nabla : MM →+ MM) (hcon : Foliation.Curves.Local.NormalModule.IsConnection Dhat nabla)
    (A : Matrix ι ι KK) (v : ι → MM) (i : ι) :
    nabla (Foliation.Curves.Local.NormalModule.matAct A v i) = Foliation.Curves.Local.NormalModule.matAct (A.map Dhat) v i + Foliation.Curves.Local.NormalModule.matAct A (fun j => nabla (v j)) i := by
  simp only [Foliation.Curves.Local.NormalModule.matAct, map_sum, Matrix.map_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hcon _ _

theorem map_derivation_one_add (Dhat : Derivation k KK KK) (eps : Matrix ι ι KK) :
    (1 + eps).map Dhat = eps.map Dhat := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, _root_.map_add, Matrix.one_apply]
  split_ifs <;> simp

theorem connection_matAct_one_add (Dhat : Derivation k KK KK) (nabla : MM →+ MM) (hcon : Foliation.Curves.Local.NormalModule.IsConnection Dhat nabla)
    (ee : ι → MM) (Comp : Matrix ι ι KK) (hee : ∀ i, nabla (ee i) = Foliation.Curves.Local.NormalModule.matAct Comp ee i)
    (eps : Matrix ι ι KK) (heps : IsUnit (1 + eps).det) (i : ι) :
    nabla (Foliation.Curves.Local.NormalModule.matAct (1 + eps) ee i) =
      Foliation.Curves.Local.NormalModule.matAct ((eps.map Dhat + (1 + eps) * Comp) * (1 + eps)⁻¹) (Foliation.Curves.Local.NormalModule.matAct (1 + eps) ee) i := by
  have hinv : (1 + eps)⁻¹ * (1 + eps) = 1 := Matrix.nonsing_inv_mul _ heps
  have hfun : (fun j => nabla (ee j)) = Foliation.Curves.Local.NormalModule.matAct Comp ee := funext hee
  calc nabla (Foliation.Curves.Local.NormalModule.matAct (1 + eps) ee i)
      = Foliation.Curves.Local.NormalModule.matAct (eps.map Dhat) ee i + Foliation.Curves.Local.NormalModule.matAct (1 + eps) (Foliation.Curves.Local.NormalModule.matAct Comp ee) i := by
        rw [Foliation.Curves.Local.NormalModule.connection_matAct Dhat nabla hcon, Foliation.Curves.Local.NormalModule.map_derivation_one_add, hfun]
    _ = Foliation.Curves.Local.NormalModule.matAct (eps.map Dhat + (1 + eps) * Comp) ee i := by
        rw [Foliation.Curves.Local.NormalModule.matAct_add (eps.map Dhat) ((1 + eps) * Comp), Foliation.Curves.Local.NormalModule.matAct_mul (1 + eps) Comp]; rfl
    _ = _ := by rw [Foliation.Curves.Local.NormalModule.matAct_mul _ (1 + eps)⁻¹, ← Foliation.Curves.Local.NormalModule.matAct_mul (1 + eps)⁻¹, hinv, Foliation.Curves.Local.NormalModule.matAct_one]

theorem gaugeTransform_sub_eq_mul_inv (Dhat : Derivation k KK KK) (Comp eps : Matrix ι ι KK) (heps : IsUnit (1 + eps).det) :
    (eps.map Dhat + (1 + eps) * Comp) * (1 + eps)⁻¹ - Comp =
      (eps.map Dhat + eps * Comp - Comp * eps) * (1 + eps)⁻¹ := by
  have h1 : (1 + eps) * (1 + eps)⁻¹ = 1 := Matrix.mul_nonsing_inv _ heps
  have key : (Comp * (1 + eps)) * (1 + eps)⁻¹ = Comp := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  calc (eps.map Dhat + (1 + eps) * Comp) * (1 + eps)⁻¹ - Comp
      = (eps.map Dhat + (1 + eps) * Comp) * (1 + eps)⁻¹ - (Comp * (1 + eps)) * (1 + eps)⁻¹ := by
        rw [key]
    _ = (eps.map Dhat + (1 + eps) * Comp - Comp * (1 + eps)) * (1 + eps)⁻¹ := by rw [_root_.sub_mul]
    _ = (eps.map Dhat + eps * Comp - Comp * eps) * (1 + eps)⁻¹ := by congr 1; noncomm_ring

end BC

section C
variable {k Ω : Type*} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem add_le_minEntryVal_gaugeTransform_sub (Dhat : Derivation k Ω Ω) (phi c0 : ℝ)
    (hphi : ∀ g, (phi : EReal) + addVal g ≤ addVal (Dhat g)) (Comp eps : Matrix ι ι Ω)
    (heps : 0 < Foliation.Curves.Local.NormalModule.minEntryVal eps) (hc0phi : c0 ≤ phi) (hc0C : (c0 : EReal) ≤ Foliation.Curves.Local.NormalModule.minEntryVal Comp) :
    Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 ≤ Foliation.Curves.Local.NormalModule.minEntryVal ((eps.map Dhat + (1 + eps) * Comp) * (1 + eps)⁻¹ - Comp) := by
  have hu := Foliation.Curves.Local.NormalModule.isUnit_det_one_add heps
  rw [Foliation.Curves.Local.NormalModule.gaugeTransform_sub_eq_mul_inv Dhat Comp eps hu]
  have hX : Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 ≤ Foliation.Curves.Local.NormalModule.minEntryVal (eps.map Dhat) := by
    calc Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 = (c0 : EReal) + Foliation.Curves.Local.NormalModule.minEntryVal eps := add_comm _ _
      _ ≤ (phi : EReal) + Foliation.Curves.Local.NormalModule.minEntryVal eps := add_le_add (EReal.coe_le_coe_iff.2 hc0phi) le_rfl
      _ ≤ _ := Foliation.Curves.Local.NormalModule.add_minEntryVal_le_minEntryVal_map eps Dhat phi hphi
  have hY : Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 ≤ Foliation.Curves.Local.NormalModule.minEntryVal (eps * Comp) := le_trans (add_le_add le_rfl hc0C) (Foliation.Curves.Local.NormalModule.minEntryVal_add_le_minEntryVal_mul _ _)
  have hZ : Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 ≤ Foliation.Curves.Local.NormalModule.minEntryVal (Comp * eps) := by
    rw [add_comm]; exact le_trans (add_le_add hc0C le_rfl) (Foliation.Curves.Local.NormalModule.minEntryVal_add_le_minEntryVal_mul _ _)
  have hS : Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 ≤ Foliation.Curves.Local.NormalModule.minEntryVal (eps.map Dhat + eps * Comp - Comp * eps) :=
    le_trans (_root_.le_min (le_trans (_root_.le_min hX hY) (Foliation.Curves.Local.NormalModule.min_minEntryVal_le_minEntryVal_add _ _)) hZ) (Foliation.Curves.Local.NormalModule.min_minEntryVal_le_minEntryVal_sub _ _)
  calc Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 = (Foliation.Curves.Local.NormalModule.minEntryVal eps + c0) + 0 := (add_zero _).symm
    _ ≤ Foliation.Curves.Local.NormalModule.minEntryVal (eps.map Dhat + eps * Comp - Comp * eps) + Foliation.Curves.Local.NormalModule.minEntryVal (1 + eps)⁻¹ :=
        add_le_add hS (Foliation.Curves.Local.NormalModule.minEntryVal_inv_one_add_nonneg heps)
    _ ≤ _ := Foliation.Curves.Local.NormalModule.minEntryVal_add_le_minEntryVal_mul _ _

end C

section D
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lt_minEntryVal_sub_mul_inv_and_bounds (T Tst : Matrix ι ι Ω) (N cT c0 Λ0 : ℝ)
    (hcT : (cT : EReal) ≤ Foliation.Curves.Local.NormalModule.minEntryVal T⁻¹) (hc00 : c0 ≤ 0) (hN : Max.max Λ0 0 - cT - c0 + 1 < N)
    (hTs : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Tst - T)) :
    ((N + cT : ℝ) : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal ((Tst - T) * T⁻¹) ∧ 0 < N + cT ∧ Λ0 < N + cT + c0 := by
  have hr : 0 < N + cT ∧ Λ0 < N + cT + c0 := by
    constructor <;> linarith [le_max_left Λ0 0, le_max_right Λ0 0]
  refine ⟨?_, hr.1, hr.2⟩
  have h1 : ((N + cT : ℝ) : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Tst - T) + cT := by
    rw [EReal.coe_add]; exact EReal.add_lt_add_right_coe hTs cT
  calc ((N + cT : ℝ) : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Tst - T) + cT := h1
    _ ≤ Foliation.Curves.Local.NormalModule.minEntryVal (Tst - T) + Foliation.Curves.Local.NormalModule.minEntryVal T⁻¹ := add_le_add le_rfl hcT
    _ ≤ _ := Foliation.Curves.Local.NormalModule.minEntryVal_add_le_minEntryVal_mul _ _

end D

section E
variable {k E Ω MM : Type*} [Field k] [CommRing E] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k E]
  [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω] [AddCommGroup MM] [Module Ω MM]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def differentialCoeffMatrix (pd : ι → Derivation k E Ω) (z : ι → E) (Ttil : Matrix ι ι E) : Matrix ι ι Ω :=
  fun i l => algebraMap E Ω (Ttil i l) + ∑ l', algebraMap E Ω (z l') * pd l (Ttil i l')

theorem differential_sum_mul_eq_matAct_differentialCoeffMatrix (pd : ι → Derivation k E Ω) (z : ι → E)
    (hz : ∀ l l', pd l (z l') = if l = l' then 1 else 0) (dz : ι → MM) (d : E → MM)
    (hd : ∀ h, d h = ∑ l, pd l h • dz l) (Ttil : Matrix ι ι E) (i : ι) :
    d (∑ l, Ttil i l * z l) = Foliation.Curves.Local.NormalModule.matAct (Foliation.Curves.Local.NormalModule.differentialCoeffMatrix pd z Ttil) dz i := by
  rw [hd]
  simp only [Foliation.Curves.Local.NormalModule.matAct]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [Foliation.Curves.Local.NormalModule.differentialCoeffMatrix, map_sum, Derivation.leibniz, hz, Algebra.smul_def, Finset.sum_add_distrib, mul_ite,
    _root_.mul_one, MulZeroClass.mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem lt_minEntryVal_differentialCoeffMatrix_sub (pd : ι → Derivation k E Ω) (z : ι → E)
    (Ttil : Matrix ι ι E) (T : Matrix ι ι Ω) (N : ℝ)
    (hz0 : ∀ l, 0 ≤ addVal (algebraMap E Ω (z l)))
    (hT : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (algebraMap E Ω) - T))
    (hdT : ∀ q, (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (pd q))) :
    (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Foliation.Curves.Local.NormalModule.differentialCoeffMatrix pd z Ttil - T) := by
  rw [Foliation.Curves.Local.NormalModule.lt_minEntryVal_iff] at hT ⊢
  intro i l
  have hsplit : (Foliation.Curves.Local.NormalModule.differentialCoeffMatrix pd z Ttil - T) i l =
      (Ttil.map (algebraMap E Ω) - T) i l + ∑ l', algebraMap E Ω (z l') * pd l (Ttil i l') := by
    simp only [Foliation.Curves.Local.NormalModule.differentialCoeffMatrix, Matrix.sub_apply, Matrix.map_apply]; ring
  rw [hsplit]
  refine lt_of_lt_of_le (lt_min (hT i l) ?_) (Foliation.Curves.Local.NormalModule.min_nu_le_nu_add' _ _)
  refine Foliation.Curves.Local.NormalModule.lt_nu_sum' _ _ _ fun l' _ => ?_
  rw [Foliation.Curves.Local.NormalModule.nu_mul_eq_add_nu]
  have := (Foliation.Curves.Local.NormalModule.lt_minEntryVal_iff.1 (hdT l)) i l'
  simp only [Matrix.map_apply] at this
  exact lt_of_lt_of_le this (le_add_of_nonneg_left (hz0 l'))

theorem lt_minEntryVal_map_sub_and_map_derivation (pd : ι → Derivation k E Ω) (T : Matrix ι ι Ω)
    (T' Ttil : Matrix ι ι E) (N : ℝ)
    (h2 : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (T'.map (algebraMap E Ω) - T))
    (h3 : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal ((Ttil - T').map (algebraMap E Ω)))
    (h3d : ∀ q, (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal ((Ttil - T').map (pd q)))
    (hT'd : ∀ q, T'.map (pd q) = 0) :
    (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (algebraMap E Ω) - T) ∧
      ∀ q, (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (pd q)) := by
  constructor
  · have : Ttil.map (algebraMap E Ω) - T =
        (Ttil - T').map (algebraMap E Ω) + (T'.map (algebraMap E Ω) - T) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, _root_.map_sub]; ring
    rw [this]; exact lt_of_lt_of_le (lt_min h3 h2) (Foliation.Curves.Local.NormalModule.min_minEntryVal_le_minEntryVal_add _ _)
  · intro q
    have : Ttil.map (pd q) = (Ttil - T').map (pd q) := by
      ext i j
      have h0 := congrFun (congrFun (hT'd q) i) j
      simp only [Matrix.map_apply, Matrix.sub_apply, _root_.map_sub, Matrix.zero_apply] at h0 ⊢
      rw [h0, sub_zero]
    rw [this]; exact h3d q

theorem differentialBasis_and_connectionMatrix_near (Dhat : Derivation k Ω Ω) (phi : ℝ)
    (hphi : ∀ g, (phi : EReal) + addVal g ≤ addVal (Dhat g))
    (nabla : MM →+ MM) (hcon : Foliation.Curves.Local.NormalModule.IsConnection Dhat nabla) (dz : Module.Basis ι Ω MM)
    (T : Matrix ι ι Ω) (hT : IsUnit T.det) (Comp : Matrix ι ι Ω)
    (hee : ∀ i, nabla (Foliation.Curves.Local.NormalModule.matAct T dz i) = Foliation.Curves.Local.NormalModule.matAct Comp (Foliation.Curves.Local.NormalModule.matAct T dz) i)
    (Λ0 N cT c0 : ℝ) (hcT : (cT : EReal) ≤ Foliation.Curves.Local.NormalModule.minEntryVal T⁻¹)
    (hc00 : c0 ≤ 0) (hc0phi : c0 ≤ phi) (hc0C : (c0 : EReal) ≤ Foliation.Curves.Local.NormalModule.minEntryVal Comp)
    (hN : Max.max Λ0 0 - cT - c0 + 1 < N)
    (pd : ι → Derivation k E Ω) (z : ι → E) (hz : ∀ l l', pd l (z l') = if l = l' then 1 else 0)
    (hz0 : ∀ l, 0 ≤ addVal (algebraMap E Ω (z l)))
    (d : E → MM) (hd : ∀ h, d h = ∑ l, pd l h • dz l)
    (Ttil : Matrix ι ι E) (hTtil : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (algebraMap E Ω) - T))
    (hdT : ∀ q, (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (pd q))) :
    LinearIndependent Ω (fun i => d (∑ l, Ttil i l * z l)) ∧
    ⊤ ≤ Submodule.span Ω (Set.range (fun i => d (∑ l, Ttil i l * z l))) ∧
    (∃ Bnew : Matrix ι ι Ω,
      ∀ i, nabla (d (∑ l, Ttil i l * z l)) = Foliation.Curves.Local.NormalModule.matAct Bnew (fun i => d (∑ l, Ttil i l * z l)) i) ∧
    ∀ Bnew : Matrix ι ι Ω,
      (∀ i, nabla (d (∑ l, Ttil i l * z l)) = Foliation.Curves.Local.NormalModule.matAct Bnew (fun i => d (∑ l, Ttil i l * z l)) i) →
      ∀ i q, (Λ0 : EReal) < addVal (Bnew i q - Comp i q) := by
  classical
  set F : ι → MM := fun i => d (∑ l, Ttil i l * z l) with hF
  set Tst := Foliation.Curves.Local.NormalModule.differentialCoeffMatrix pd z Ttil with hTst_def
  set eps := (Tst - T) * T⁻¹ with heps_def
  have h4 : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Tst - T) := Foliation.Curves.Local.NormalModule.lt_minEntryVal_differentialCoeffMatrix_sub pd z Ttil T N hz0 hTtil hdT
  obtain ⟨hepsN, hNc, hΛ⟩ := Foliation.Curves.Local.NormalModule.lt_minEntryVal_sub_mul_inv_and_bounds T Tst N cT c0 Λ0 hcT hc00 hN h4
  have heps : 0 < Foliation.Curves.Local.NormalModule.minEntryVal eps := lt_trans (by exact_mod_cast hNc) hepsN
  have hu := Foliation.Curves.Local.NormalModule.isUnit_det_one_add heps
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  have hTst : Tst = (1 + eps) * T := by
    rw [heps_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hTinv, Matrix.mul_one]; abel
  have hnew : F = Foliation.Curves.Local.NormalModule.matAct (1 + eps) (Foliation.Curves.Local.NormalModule.matAct T dz) := by
    funext i
    rw [hF]
    simp only
    rw [Foliation.Curves.Local.NormalModule.differential_sum_mul_eq_matAct_differentialCoeffMatrix pd z hz dz d hd Ttil i, ← Foliation.Curves.Local.NormalModule.matAct_mul, ← hTst]
  set ee := Foliation.Curves.Local.NormalModule.matAct T dz with hee_def
  set B := (eps.map Dhat + (1 + eps) * Comp) * (1 + eps)⁻¹ with hB
  have hnab : ∀ i, nabla (F i) = Foliation.Curves.Local.NormalModule.matAct B F i := by
    intro i; rw [hnew]; exact Foliation.Curves.Local.NormalModule.connection_matAct_one_add Dhat nabla hcon ee Comp hee eps hu i
  have hMu : IsUnit ((1 + eps) * T).det := by rw [Matrix.det_mul]; exact hu.mul hT
  have hback : ∀ j, dz j = Foliation.Curves.Local.NormalModule.matAct ((1 + eps) * T)⁻¹ F j := by
    intro j
    rw [hnew, hee_def, ← Foliation.Curves.Local.NormalModule.matAct_mul (1 + eps) T, ← Foliation.Curves.Local.NormalModule.matAct_mul, Matrix.nonsing_inv_mul _ hMu, Foliation.Curves.Local.NormalModule.matAct_one]
  have hspan : ⊤ ≤ Submodule.span Ω (Set.range F) := by
    rw [← dz.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    rw [hback j]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω F := by
    have := Module.Finite.of_basis dz
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan (Module.finrank_eq_card_basis dz).symm
  refine ⟨hli, hspan, ⟨B, hnab⟩, fun Bnew hBnew i q => ?_⟩
  have hBeq : Bnew i q = B i q := by
    have h0 : ∑ j, (Bnew i j - B i j) • F j = 0 := by
      have := (hBnew i).symm.trans (hnab i)
      simp only [Foliation.Curves.Local.NormalModule.matAct] at this
      simp only [sub_smul, Finset.sum_sub_distrib, this, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 q)
  rw [hBeq]
  have hbd := Foliation.Curves.Local.NormalModule.add_le_minEntryVal_gaugeTransform_sub Dhat phi c0 hphi Comp eps heps hc0phi hc0C
  have h1 : (Λ0 : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 := by
    calc (Λ0 : EReal) < ((N + cT + c0 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 hΛ
      _ = ((N + cT : ℝ) : EReal) + c0 := by rw [EReal.coe_add]
      _ < Foliation.Curves.Local.NormalModule.minEntryVal eps + c0 := EReal.add_lt_add_right_coe hepsN c0
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 hbd) (by rw [← Matrix.sub_apply]; exact Foliation.Curves.Local.NormalModule.minEntryVal_le _ i q)

theorem differentialBasis_and_connectionMatrix_near_companion {n : ℕ} (Dhat : Derivation k Ω Ω) (phi : ℝ)
    (hphi : ∀ g, (phi : EReal) + addVal g ≤ addVal (Dhat g))
    (nabla : MM →+ MM) (hcon : Foliation.Curves.Local.NormalModule.IsConnection Dhat nabla) (dz : Module.Basis (Fin n) Ω MM)
    (ω : MM) (α : Fin n → Ω) (hlast : (⇑nabla)^[n] ω = -∑ q : Fin n, α q • (⇑nabla)^[q] ω)
    (T : Matrix (Fin n) (Fin n) Ω) (hT : IsUnit T.det) (hTω : ∀ i : Fin n, (⇑nabla)^[i] ω = Foliation.Curves.Local.NormalModule.matAct T dz i)
    (Λ0 N cT c0 : ℝ) (hcT : (cT : EReal) ≤ Foliation.Curves.Local.NormalModule.minEntryVal T⁻¹)
    (hc00 : c0 ≤ 0) (hc0phi : c0 ≤ phi) (hc0α : ∀ q, (c0 : EReal) ≤ addVal (α q))
    (hN : Max.max Λ0 0 - cT - c0 + 1 < N)
    (pd : Fin n → Derivation k E Ω) (z : Fin n → E) (hz : ∀ l l', pd l (z l') = if l = l' then 1 else 0)
    (hz0 : ∀ l, 0 ≤ addVal (algebraMap E Ω (z l)))
    (d : E → MM) (hd : ∀ h, d h = ∑ l, pd l h • dz l)
    (Ttil : Matrix (Fin n) (Fin n) E) (hTtil : (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (algebraMap E Ω) - T))
    (hdT : ∀ q, (N : EReal) < Foliation.Curves.Local.NormalModule.minEntryVal (Ttil.map (pd q))) :
    LinearIndependent Ω (fun i => d (∑ l, Ttil i l * z l)) ∧
    ⊤ ≤ Submodule.span Ω (Set.range (fun i => d (∑ l, Ttil i l * z l))) ∧
    (∃ Bnew : Matrix (Fin n) (Fin n) Ω,
      ∀ i, nabla (d (∑ l, Ttil i l * z l)) = Foliation.Curves.Local.NormalModule.matAct Bnew (fun i => d (∑ l, Ttil i l * z l)) i) ∧
    ∀ Bnew : Matrix (Fin n) (Fin n) Ω,
      (∀ i, nabla (d (∑ l, Ttil i l * z l)) = Foliation.Curves.Local.NormalModule.matAct Bnew (fun i => d (∑ l, Ttil i l * z l)) i) →
      ∀ i q, (Λ0 : EReal) < addVal (Bnew i q - Foliation.Curves.Local.NormalModule.companion α i q) := by
  have hee_fun : Foliation.Curves.Local.NormalModule.matAct T dz = fun i : Fin n => (⇑nabla)^[i] ω := funext fun i => (hTω i).symm
  have hee : ∀ i, nabla (Foliation.Curves.Local.NormalModule.matAct T dz i) = Foliation.Curves.Local.NormalModule.matAct (Foliation.Curves.Local.NormalModule.companion α) (Foliation.Curves.Local.NormalModule.matAct T dz) i := by
    intro i; rw [hee_fun]; exact Foliation.Curves.Local.NormalModule.nabla_iterate_eq_matAct_companion nabla ω α hlast i
  exact Foliation.Curves.Local.NormalModule.differentialBasis_and_connectionMatrix_near Dhat phi hphi nabla hcon dz T hT (Foliation.Curves.Local.NormalModule.companion α) hee Λ0 N cT c0 hcT hc00 hc0phi
    (Foliation.Curves.Local.NormalModule.le_minEntryVal_companion α c0 hc00 hc0α) hN pd z hz hz0 d hd Ttil hTtil hdT

end E

end

end Foliation.Curves.Local.NormalModule
