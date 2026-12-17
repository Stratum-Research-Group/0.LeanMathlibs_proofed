import Mathlib
import Foliation.CodimOne.ClosedForms.LogFrobeniusOneVariable

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms.LogFrobenius

noncomputable section

section Hyper

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem exists_isUnit_of_sum_eq_one {ι : Type*} (s : Finset ι) (x : ι → MvPowerSeries σ K)
    (h : ∑ i ∈ s, x i = 1) : ∃ i ∈ s, IsUnit (x i) := by
  by_contra hc
  push_neg at hc
  have : ∑ i ∈ s, x i ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
    Ideal.sum_mem _ fun i hi => (IsLocalRing.mem_maximalIdeal _).mpr (hc i hi)
  rw [h] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp this isUnit_one

theorem sum_smul_derivation_apply {ι : Type*} [Fintype ι] (β : ι → MvPowerSeries σ K)
    (Y : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    (∑ k, β k • Y k) f = ∑ k, β k * Y k f := by
  rw [derivation_sum_apply]; simp [Derivation.smul_apply]

variable {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {r : ℕ}
  {b : Fin (r + 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)}
  {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} {w : MvPowerSeries σ K}
  {cD : Fin (r + 1) → MvPowerSeries σ K} {j1 : Fin (r + 1)}

def basisKillingVar (b : Fin (r + 1) → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (w : MvPowerSeries σ K) (j1 : Fin (r + 1))
    (k : Fin r) : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  b (j1.succAbove k) - (b (j1.succAbove k) w) • D

theorem basisKillingVar_apply_var (hDw : D w = 1) (k : Fin r) : basisKillingVar b D w j1 k w = 0 := by
  simp [basisKillingVar, Derivation.smul_apply, hDw]

theorem basisKillingVar_mem (hb : IsBasisOfDerivationSubmodule K TT b) (hD : D ∈ TT) (k : Fin r) : basisKillingVar b D w j1 k ∈ TT :=
  TT.sub_mem (hb.1 _) (TT.smul_mem _ hD)

theorem exists_eq_sum_basisKillingVar (hb : IsBasisOfDerivationSubmodule K TT b) (hcD : D = ∑ j, cD j • b j) (hu : IsUnit (cD j1)) (hDw : D w = 1)
    (Y : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (hY : Y ∈ TT) (hYw : Y w = 0) :
    ∃ β : Fin r → MvPowerSeries σ K, Y = ∑ k, β k • basisKillingVar b D w j1 k := by
  obtain ⟨y, hy, -⟩ := hb.2 Y hY
  obtain ⟨u, hu1⟩ := hu.exists_left_inv
  refine ⟨fun k => y (j1.succAbove k) - y j1 * u * cD (j1.succAbove k), Derivation.ext fun f => ?_⟩
  have hev : ∀ (c : Fin (r + 1) → MvPowerSeries σ K) (g : MvPowerSeries σ K),
      (∑ j, c j • b j) g = c j1 * b j1 g + ∑ k, c (j1.succAbove k) * b (j1.succAbove k) g := fun c g => by
    rw [sum_smul_derivation_apply, Fin.sum_univ_succAbove _ j1]
  have hYf := hev y f
  have hDf := hev cD f
  have hYw' := hev y w
  have hDw' := hev cD w
  rw [← hy] at hYf hYw'
  rw [← hcD] at hDf hDw'
  rw [hYw] at hYw'
  rw [hDw] at hDw'
  rw [sum_smul_derivation_apply]
  simp only [basisKillingVar, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  have e1 : ∑ k : Fin r, (y (j1.succAbove k) - y j1 * u * cD (j1.succAbove k)) *
      (b (j1.succAbove k) f - b (j1.succAbove k) w * D f) =
      ∑ k : Fin r, y (j1.succAbove k) * b (j1.succAbove k) f
        - y j1 * u * ∑ k : Fin r, cD (j1.succAbove k) * b (j1.succAbove k) f
        - D f * ∑ k : Fin r, y (j1.succAbove k) * b (j1.succAbove k) w
        + y j1 * u * D f * ∑ k : Fin r, cD (j1.succAbove k) * b (j1.succAbove k) w := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e1]
  linear_combination hYf + (-(y j1 * u)) * hDf + (-(D f)) * hYw' + (y j1 * u * D f) * hDw' +
    (-(y j1 * b j1 f) + D f * y j1 * b j1 w) * hu1

theorem basisKillingVar_coeff_unique (hb : IsBasisOfDerivationSubmodule K TT b) (hcD : D = ∑ j, cD j • b j) (hu : IsUnit (cD j1))
    (β β' : Fin r → MvPowerSeries σ K)
    (h : ∑ k, β k • basisKillingVar b D w j1 k = ∑ k, β' k • basisKillingVar b D w j1 k) : β = β' := by
  obtain ⟨u, hu1⟩ := hu.exists_left_inv
  set γ : Fin r → MvPowerSeries σ K := β - β' with hγ
  have hγ0 : ∀ f, ∑ k, γ k * (b (j1.succAbove k) f - b (j1.succAbove k) w * D f) = 0 := by
    intro f
    have := congrArg (fun E : Derivation K _ _ => E f) h
    simp only [sum_smul_derivation_apply, basisKillingVar, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul] at this
    rw [hγ]
    simp only [Pi.sub_apply, sub_mul]
    rw [Finset.sum_sub_distrib, this, sub_self]
  set g : MvPowerSeries σ K := ∑ k, γ k * b (j1.succAbove k) w with hg
  set z : Fin (r + 1) → MvPowerSeries σ K := fun j => Fin.insertNth (α := fun _ => MvPowerSeries σ K) j1 0 γ j - g * cD j with hz
  obtain ⟨c0, -, huniq⟩ := hb.2 0 (Submodule.zero_mem _)
  have hzc : z = c0 := huniq z (by
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply, sum_smul_derivation_apply, Fin.sum_univ_succAbove _ j1]
    simp only [hz, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have h1 := hγ0 f
    have hDf : D f = cD j1 * b j1 f + ∑ k, cD (j1.succAbove k) * b (j1.succAbove k) f := by
      rw [hcD, sum_smul_derivation_apply, Fin.sum_univ_succAbove _ j1]
    have e1 : ∑ k : Fin r, (γ k - g * cD (j1.succAbove k)) * b (j1.succAbove k) f =
        ∑ k : Fin r, γ k * b (j1.succAbove k) f - g * ∑ k : Fin r, cD (j1.succAbove k) * b (j1.succAbove k) f := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k : Fin r, γ k * (b (j1.succAbove k) f - b (j1.succAbove k) w * D f) =
        ∑ k : Fin r, γ k * b (j1.succAbove k) f - g * D f := by
      rw [hg, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    rw [e2] at h1
    linear_combination (-1 : MvPowerSeries σ K) * h1 - g * hDf)
  have h0c : (0 : Fin (r + 1) → MvPowerSeries σ K) = c0 := huniq 0 (by simp)
  have hz0 : z = 0 := hzc.trans h0c.symm
  have hgz : g = 0 := by
    have := congrFun hz0 j1
    simp only [hz, Fin.insertNth_apply_same, Pi.zero_apply, zero_sub, neg_eq_zero] at this
    linear_combination u * this - g * hu1
  funext k
  have := congrFun hz0 (j1.succAbove k)
  simp only [hz, Fin.insertNth_apply_succAbove, hgz, MulZeroClass.zero_mul, sub_zero, Pi.zero_apply] at this
  have : (β - β') k = 0 := this
  simpa [sub_eq_zero] using this

end Hyper

section ODE

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ] {r : ℕ}
variable (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (A : Fin r → Fin r → MvPowerSeries σ K)

def derivMatrixSeq : ℕ → Fin r → Fin r → MvPowerSeries σ K
  | 0 => fun k l => if k = l then 1 else 0
  | n + 1 => fun k l => D (derivMatrixSeq n k l) + ∑ m, derivMatrixSeq n k m * A m l

variable (w : MvPowerSeries σ K)

def matrixOdeSolutionTerm (k l : Fin r) (n : ℕ) : MvPowerSeries σ K := C ((n.factorial : K))⁻¹ * ((-w) ^ n * derivMatrixSeq D A n k l)

def matrixOdeSolution (k l : Fin r) : MvPowerSeries σ K := adicSum (matrixOdeSolutionTerm D A w k l)

variable {D A w}

theorem matrixOdeSolutionTerm_mem_pow (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (k l : Fin r) (n : ℕ) :
    matrixOdeSolutionTerm D A w k l n ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n :=
  Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hw) n))

theorem apply_sum_range_matrixOdeSolutionTerm (hDw : D w = 1) (N : ℕ) (k l : Fin r) :
    D (∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k l n) +
        ∑ m, (∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k m n) * A m l =
      C ((N.factorial : K))⁻¹ * ((-w) ^ N * derivMatrixSeq D A (N + 1) k l) := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, matrixOdeSolutionTerm, pow_zero, _root_.one_mul, Nat.factorial_zero, Nat.cast_one,
      inv_one, map_one]
    rfl
  | succ N ih =>
    have hs : ∀ m, ∑ n ∈ Finset.range (N + 1 + 1), matrixOdeSolutionTerm D A w k m n =
        ∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k m n + matrixOdeSolutionTerm D A w k m (N + 1) := fun m =>
      Finset.sum_range_succ _ _
    simp only [hs, map_add, _root_.add_mul, Finset.sum_add_distrib]
    have hC : ∀ (c : K) (y : MvPowerSeries σ K), D (C c * y) = C c * D y := fun c y => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have : D (C c) = 0 := D.map_algebraMap c
      rw [this, MulZeroClass.mul_zero, add_zero]
    have hDg : D (matrixOdeSolutionTerm D A w k l (N + 1)) = C (((N + 1).factorial : K))⁻¹ *
        ((-w) ^ (N + 1) * D (derivMatrixSeq D A (N + 1) k l) +
          derivMatrixSeq D A (N + 1) k l * (((N + 1 : ℕ) : MvPowerSeries σ K) * ((-w) ^ N * -1))) := by
      rw [matrixOdeSolutionTerm, hC, Derivation.leibniz, Derivation.leibniz_pow, map_neg, hDw]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have hgA : ∑ m, matrixOdeSolutionTerm D A w k m (N + 1) * A m l = C (((N + 1).factorial : K))⁻¹ *
        ((-w) ^ (N + 1) * ∑ m, derivMatrixSeq D A (N + 1) k m * A m l) := by
      simp only [matrixOdeSolutionTerm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hA : derivMatrixSeq D A (N + 1 + 1) k l = D (derivMatrixSeq D A (N + 1) k l) + ∑ m, derivMatrixSeq D A (N + 1) k m * A m l := rfl
    rw [hDg, hgA, hA]
    have h := C_inv_factorial_succ_mul_succ (K := K) (σ := σ) N
    linear_combination ih + (-((-w) ^ N * derivMatrixSeq D A (N + 1) k l)) * h

theorem apply_matrixOdeSolution_add_mul_eq_zero (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) (k l : Fin r) :
    D (matrixOdeSolution D A w k l) + ∑ m, matrixOdeSolution D A w k m * A m l = 0 := by
  apply eq_zero_of_forall_mem_pow
  intro N
  have h1 := derivationMapsPowSuccToPow K (MvPowerSeries σ K) D (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) N _
    (adicSum_sub_sum_range_mem_pow _ (matrixOdeSolutionTerm_mem_pow (D := D) (A := A) hw k l) (N + 1))
  have h2 : ∑ m, (matrixOdeSolution D A w k m - ∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k m n) * A m l ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N :=
    Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (by omega) (adicSum_sub_sum_range_mem_pow _ (matrixOdeSolutionTerm_mem_pow (D := D) (A := A) hw k m) (N + 1)))
  have h3 : C ((N.factorial : K))⁻¹ * ((-w) ^ N * derivMatrixSeq D A (N + 1) k l) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N :=
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hw) N))
  have e : D (matrixOdeSolution D A w k l) + ∑ m, matrixOdeSolution D A w k m * A m l =
      D (matrixOdeSolution D A w k l - ∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k l n) +
        ∑ m, (matrixOdeSolution D A w k m - ∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k m n) * A m l +
      (D (∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k l n) +
        ∑ m, (∑ n ∈ Finset.range (N + 1), matrixOdeSolutionTerm D A w k m n) * A m l) := by
    rw [map_sub]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e, apply_sum_range_matrixOdeSolutionTerm hDw N k l]
  exact add_mem (add_mem h1 h2) h3

theorem constantCoeff_matrixOdeSolution (k l : Fin r) : constantCoeff (matrixOdeSolution D A w k l) = if k = l then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, matrixOdeSolution, coeff_adicSum]
  simp only [map_zero, zero_add, Finset.sum_range_one, matrixOdeSolutionTerm, pow_zero, _root_.one_mul, Nat.factorial_zero,
    Nat.cast_one, inv_one, map_one, derivMatrixSeq]
  split_ifs <;> simp

theorem isUnit_det_matrixOdeSolution : IsUnit (Matrix.of (matrixOdeSolution D A w)).det := by
  rw [isUnit_iff_constantCoeff, RingHom.map_det]
  have : (constantCoeff : MvPowerSeries σ K →+* K).mapMatrix (Matrix.of (matrixOdeSolution D A w)) = 1 := by
    ext k l
    simp [Matrix.one_apply, constantCoeff_matrixOdeSolution]
  rw [this, Matrix.det_one]
  exact isUnit_one

end ODE

section Zbasis

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ]

theorem sum_smul_sum_smul_eq_vecMul {r : ℕ} (Y : Fin r → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (G : Matrix (Fin r) (Fin r) (MvPowerSeries σ K)) (h : Fin r → MvPowerSeries σ K) :
    ∑ k, h k • (∑ l, G k l • Y l) = ∑ l, (Matrix.vecMul h G) l • Y l := by
  refine Derivation.ext fun f => ?_
  simp only [sum_smul_derivation_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

theorem exists_commuting_basis_killing_var {B : Finset σ}
    {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))} {ρ : ℕ}
    (hTT : IsFreeInvolutiveLogModule K B TT ρ) {D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)} (hD : D ∈ TT)
    {w : MvPowerSeries σ K} (hw : w ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (hDw : D w = 1) :
    ∃ r : ℕ, ρ = r + 1 ∧ ∃ Z : Fin r → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K),
      (∀ k, Z k ∈ TT ∧ Z k w = 0 ∧ ⁅D, Z k⁆ = 0) ∧
      (∀ Y ∈ TT, Y w = 0 → ∃ h : Fin r → MvPowerSeries σ K, Y = ∑ k, h k • Z k) ∧
      (∀ h h' : Fin r → MvPowerSeries σ K, ∑ k, h k • Z k = ∑ k, h' k • Z k → h = h') := by
  obtain ⟨b, hb⟩ := hTT.2.1
  obtain ⟨cD, hcD, -⟩ := hb.2 D hD
  have hsum : ∑ j ∈ Finset.univ, cD j * b j w = 1 := by
    rw [← hDw, hcD, sum_smul_derivation_apply]
  obtain ⟨j1, -, hj1⟩ := exists_isUnit_of_sum_eq_one Finset.univ _ hsum
  have hu : IsUnit (cD j1) := isUnit_of_mul_isUnit_left hj1
  obtain ⟨r, rfl⟩ : ∃ r, ρ = r + 1 := ⟨ρ - 1, by have := j1.pos; omega⟩
  refine ⟨r, rfl, ?_⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = basisKillingVar b D w j1 := ⟨_, rfl⟩
  have hYmem : ∀ k, Y k ∈ TT := fun k => hYdef ▸ basisKillingVar_mem hb hD k
  have hYw : ∀ k, Y k w = 0 := fun k => hYdef ▸ basisKillingVar_apply_var hDw k
  have hAex : ∀ k, ∃ a : Fin r → MvPowerSeries σ K, ⁅D, Y k⁆ = ∑ l, a l • Y l := fun k =>
    by
      rw [hYdef]
      exact exists_eq_sum_basisKillingVar hb hcD hu hDw _ (hTT.2.2 _ hD _ (basisKillingVar_mem hb hD k)) (by
        rw [Derivation.commutator_apply, basisKillingVar_apply_var hDw, hDw, map_zero, Derivation.map_one_eq_zero, sub_zero])
  choose A hA using hAex
  obtain ⟨G, hG⟩ : ∃ G, G = matrixOdeSolution D A w := ⟨_, rfl⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Matrix (Fin r) (Fin r) (MvPowerSeries σ K), Gm = Matrix.of G := ⟨_, rfl⟩
  have hdet : IsUnit Gm.det := by rw [hGm, hG]; exact isUnit_det_matrixOdeSolution
  refine ⟨fun k => ∑ l, G k l • Y l, fun k => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun l _ => TT.smul_mem _ (hYmem l)
  · rw [sum_smul_derivation_apply]; simp [hYw]
  · refine Derivation.ext fun f => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply, sum_smul_derivation_apply, sum_smul_derivation_apply, map_sum,
      ← Finset.sum_sub_distrib]
    have hl : ∀ l, D (G k l * Y l f) - G k l * Y l (D f) =
        D (G k l) * Y l f + ∑ m, G k l * A l m * Y m f := by
      intro l
      have hb' := congrArg (fun E : Derivation K _ _ => E f) (hA l)
      simp only [Derivation.commutator_apply, sum_smul_derivation_apply] at hb'
      have e : ∑ m, G k l * A l m * Y m f = G k l * ∑ m, A l m * Y m f := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, e]
      linear_combination (G k l) * hb'
    rw [Finset.sum_congr rfl fun l _ => hl l]
    have key : ∑ l, (D (G k l) * Y l f + ∑ m, G k l * A l m * Y m f) =
        ∑ m, (D (G k m) + ∑ l, G k l * A l m) * Y m f := by
      simp only [_root_.add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_right_inj]
      exact Finset.sum_comm
    rw [key]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hG, apply_matrixOdeSolution_add_mul_eq_zero hw hDw k m, MulZeroClass.zero_mul]
  · intro Y' hY' hY'w
    obtain ⟨β, hβ⟩ := exists_eq_sum_basisKillingVar hb hcD hu hDw Y' hY' hY'w
    rw [← hYdef] at hβ
    refine ⟨Matrix.vecMul β Gm⁻¹, ?_⟩
    have hGG : ∀ k l, G k l = Gm k l := fun k l => by rw [hGm]; rfl
    have : ∑ k, (Matrix.vecMul β Gm⁻¹) k • (∑ l, G k l • Y l) =
        ∑ l, (Matrix.vecMul (Matrix.vecMul β Gm⁻¹) Gm) l • Y l := by
      simp only [hGG]; exact LogFrobenius.sum_smul_sum_smul_eq_vecMul Y Gm _
    rw [this, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
    exact hβ
  · intro h h' hh
    have hGG : ∀ k l, G k l = Gm k l := fun k l => by rw [hGm]; rfl
    simp only [hGG] at hh
    rw [LogFrobenius.sum_smul_sum_smul_eq_vecMul Y Gm, LogFrobenius.sum_smul_sum_smul_eq_vecMul Y Gm, hYdef] at hh
    have h1 := basisKillingVar_coeff_unique hb hcD hu _ _ hh
    have h2 := congrArg (fun v => Matrix.vecMul v Gm⁻¹) h1
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one] at h2
    exact h2

end Zbasis

end

end Foliation.CodimOne.ClosedForms.LogFrobenius
