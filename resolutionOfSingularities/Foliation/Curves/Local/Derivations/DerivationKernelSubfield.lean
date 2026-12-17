import Foliation.Curves.Local.Derivations.FrameTowerBasics

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem derivation_eval_of_coeff_apply_eq_zero {A : Type*} [Field A] [Algebra k A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module k M] (D : Derivation k A M) (q : A[X]) (hq : ∀ i, D (q.coeff i) = 0) (a : A) :
    D (q.eval a) = (q.derivative.eval a) • D a := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp),
    _root_.map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, hq i, smul_zero, add_zero, Derivation.leibniz_pow, mul_smul, mul_smul,
    Nat.cast_smul_eq_nsmul]

variable {L : IntermediateField k Ω} {M : Type*} [AddCommGroup M] [Module L M] [Module k M]

def derivationKernelField (D : Derivation k L M) : IntermediateField k Ω where
  carrier := {a | ∃ h : a ∈ L, D ⟨a, h⟩ = 0}
  mul_mem' := by
    rintro a b ⟨ha, hDa⟩ ⟨hb, hDb⟩
    refine ⟨L.mul_mem ha hb, ?_⟩
    have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, Derivation.leibniz, hDa, hDb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    rintro a b ⟨ha, hDa⟩ ⟨hb, hDb⟩
    refine ⟨L.add_mem ha hb, ?_⟩
    have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, _root_.map_add, hDa, hDb, add_zero]
  algebraMap_mem' := by
    intro c
    refine ⟨L.algebraMap_mem c, ?_⟩
    have : (⟨algebraMap k Ω c, L.algebraMap_mem c⟩ : L) = algebraMap k L c := rfl
    rw [this, Derivation.map_algebraMap]
  inv_mem' := by
    rintro a ⟨ha, hDa⟩
    refine ⟨L.inv_mem ha, ?_⟩
    have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = (⟨a, ha⟩ : L)⁻¹ := rfl
    rw [this, Derivation.leibniz_inv, hDa, smul_zero]

theorem mem_derivationKernelField {D : Derivation k L M} {a : Ω} : a ∈ derivationKernelField D ↔ ∃ h : a ∈ L, D ⟨a, h⟩ = 0 :=
  Iff.rfl

theorem derivationKernelField_le (D : Derivation k L M) : derivationKernelField D ≤ L := fun _ h => h.1

theorem apply_eq_zero_of_mem_derivationKernelField {D : Derivation k L M} {a : L} (h : (a : Ω) ∈ derivationKernelField D) : D a = 0 := by
  obtain ⟨_, h⟩ := h
  exact h

theorem mem_derivationKernelField_of_apply_eq_zero {D : Derivation k L M} {a : L} (h : D a = 0) : (a : Ω) ∈ derivationKernelField D :=
  ⟨a.2, h⟩

theorem mem_derivationKernelField_of_isIntegral [CharZero k] [NoZeroSMulDivisors L M] (D : Derivation k L M)
    {E : IntermediateField k Ω} (hE : E ≤ derivationKernelField D) {a : Ω} (haL : a ∈ L) (hint : IsIntegral E a) :
    a ∈ derivationKernelField D := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hEL : E ≤ L := le_trans hE (derivationKernelField_le D)
  set p := minpoly E a with hp
  let φ : E →+* L := (IntermediateField.inclusion hEL).toRingHom
  set q := p.map φ with hq
  have hqc : ∀ i, D (q.coeff i) = 0 := by
    intro i
    rw [hq, Polynomial.coeff_map]
    obtain ⟨_, h⟩ := hE (p.coeff i).2
    exact h
  have hcoe : ∀ r : E[X], (((r.map φ).eval (⟨a, haL⟩ : L) : L) : Ω) = Polynomial.aeval a r := by
    intro r
    rw [Polynomial.eval_map, Polynomial.aeval_def]
    have := Polynomial.hom_eval₂ r φ (L.val.toRingHom) (⟨a, haL⟩ : L)
    have hc : (L.val.toRingHom).comp φ = algebraMap E Ω := RingHom.ext fun _ => rfl
    rw [hc] at this
    exact this
  have h0 : q.eval (⟨a, haL⟩ : L) = 0 := by
    apply Subtype.ext
    rw [hq, hcoe]
    simp [hp, minpoly.aeval]
  have hd : q.derivative.eval (⟨a, haL⟩ : L) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : L => (z : Ω)) h
    simp only [hq, Polynomial.derivative_map] at h'
    rw [hcoe] at h'
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval E a) (by simpa using h')
  refine ⟨haL, ?_⟩
  have := derivation_eval_of_coeff_apply_eq_zero D q hqc ⟨a, haL⟩
  rw [h0, _root_.map_zero] at this
  exact (smul_eq_zero.mp this.symm).resolve_left hd

theorem relAlgClosure_le_derivationKernelField [CharZero k] [NoZeroSMulDivisors L M] (D : Derivation k L M)
    {E : IntermediateField k Ω} (hE : E ≤ derivationKernelField D) (hL : relAlgClosure E ≤ L) : relAlgClosure E ≤ derivationKernelField D :=
  fun a ha => mem_derivationKernelField_of_isIntegral D hE (hL ha) ((mem_relAlgClosure_iff E a).1 ha)

theorem adjoin_le_derivationKernelField (D : Derivation k L M) {S : Set Ω} (hS : S ⊆ derivationKernelField D) :
    IntermediateField.adjoin k S ≤ derivationKernelField D :=
  IntermediateField.adjoin_le_iff.2 hS

section LogD
variable {A : Type*} [Field A] [Algebra k A] {N : Type*} [AddCommGroup N] [Module A N] [Module k N]

def HasLogDeriv (D : Derivation k A N) (a : A) (m : N) : Prop := D a = a • m

theorem hasLogDeriv_one (D : Derivation k A N) : HasLogDeriv D 1 0 := by
  simp [HasLogDeriv]

theorem hasLogDeriv_mul {D : Derivation k A N} {a b : A} {m m' : N} (ha : HasLogDeriv D a m) (hb : HasLogDeriv D b m') :
    HasLogDeriv D (a * b) (m + m') := by
  unfold HasLogDeriv at *
  rw [Derivation.leibniz, ha, hb, smul_add, smul_smul, smul_smul, mul_comm b a, add_comm]

theorem hasLogDeriv_inv {D : Derivation k A N} {a : A} {m : N} (ha0 : a ≠ 0) (ha : HasLogDeriv D a m) :
    HasLogDeriv D a⁻¹ (-m) := by
  unfold HasLogDeriv at *
  rw [Derivation.leibniz_inv, ha, smul_smul, smul_neg, ← neg_smul]
  congr 1
  field_simp

theorem hasLogDeriv_zpow {D : Derivation k A N} {a : A} {m : N} (ha0 : a ≠ 0) (ha : HasLogDeriv D a m) (n : ℤ) :
    HasLogDeriv D (a ^ n) (n • m) := by
  induction n using Int.induction_on with
  | zero => simpa using hasLogDeriv_one D
  | succ n ih =>
    rw [zpow_add_one₀ ha0, add_smul, one_smul]
    exact hasLogDeriv_mul ih ha
  | pred n ih =>
    rw [zpow_sub_one₀ ha0, sub_smul, one_smul, sub_eq_add_neg]
    exact hasLogDeriv_mul ih (hasLogDeriv_inv ha0 ha)

theorem hasLogDeriv_prod {D : Derivation k A N} {ι : Type*} (s : Finset ι) (f : ι → A) (m : ι → N)
    (h : ∀ i ∈ s, HasLogDeriv D (f i) (m i)) : HasLogDeriv D (∏ i ∈ s, f i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLogDeriv_one D
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hasLogDeriv_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasLogDeriv_zero_iff {D : Derivation k A N} {a : A} : HasLogDeriv D a 0 ↔ D a = 0 := by
  simp [HasLogDeriv]

end LogD

section Lattice
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_eq_sum_zsmul_gam_of_mem_Lat (b : BaseChart F) {γ : ℝ} (hγ : γ ∈ b.lattice) :
    ∃ n : Fin F.valueRank → ℤ, γ = ∑ i, n i • b.exponent i := by
  unfold BaseChart.lattice at hγ
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    classical
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨n', rfl⟩ := hy
    exact ⟨n + n', by rw [← Finset.sum_add_distrib]; simp [add_smul]⟩
  | neg x _ hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨-n, by rw [← Finset.sum_neg_distrib]; simp [neg_smul]⟩

theorem xpow_finset_sum (hF : F.IsMonomialFrame) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ divisibleValueGroup K) : F.valuePow (∑ i ∈ s, f i) = ∏ i ∈ s, F.valuePow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xpow_zero hF
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      hF.valuePow_add _ (hf i (Finset.mem_insert_self _ _)) _
        (Submodule.sum_mem _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem xpow_sum_zsmul_gam (hF : F.IsMonomialFrame) {b : BaseChart F} (hb : b.IsBaseChart) (n : Fin F.valueRank → ℤ) :
    F.valuePow (∑ i, n i • b.exponent i) = ∏ i, b.monomial i ^ n i := by
  rw [xpow_finset_sum hF _ _ fun i _ => zsmul_mem (hb.exponent_mem i) _]
  exact Finset.prod_congr rfl fun i _ => xpow_zsmul hF (hb.exponent_mem i) _

theorem mem_divisibleValueGroup_of_mem_Lat {b : BaseChart F} (hb : b.IsBaseChart) {γ : ℝ} (hγ : γ ∈ b.lattice) : γ ∈ divisibleValueGroup K := by
  obtain ⟨n, rfl⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat b hγ
  exact Submodule.sum_mem _ fun i _ => zsmul_mem (hb.exponent_mem i) _

theorem base_xp_ne_zero (hF : F.IsMonomialFrame) {b : BaseChart F} (hb : b.IsBaseChart) (i : Fin F.valueRank) : b.monomial i ≠ 0 :=
  hF.valuePow_ne_zero _ (hb.exponent_mem i)

theorem xpow_mem_of_forall_xp_mem (hF : F.IsMonomialFrame) {b : BaseChart F} (hb : b.IsBaseChart) {E : IntermediateField k Ω}
    (hE : ∀ i, b.monomial i ∈ E) {γ : ℝ} (hγ : γ ∈ b.lattice) : F.valuePow γ ∈ E := by
  obtain ⟨n, rfl⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat b hγ
  rw [xpow_sum_zsmul_gam hF hb]
  exact prod_mem fun i _ => zpow_mem (hE i) _

end Lattice

end Foliation.Curves.Local.Derivations
