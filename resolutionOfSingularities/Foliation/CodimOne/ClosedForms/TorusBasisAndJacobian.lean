import Mathlib
import Foliation.CodimOne.ClosedForms.CommonWeightZeroVectors
import Foliation.CodimOne.PowerSeries.JacobianCriterion

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

section H

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

theorem eq_zero_of_mem_maximalIdeal_pow_forall (f : 𝓡) (h : ∀ n : ℕ, f ∈ 𝔪 ^ n) : f = 0 := by
  ext e
  rw [_root_.map_zero]
  exact Foliation.CodimOne.ClosedForms.mvPowerSeries_coeff_eq_zero_of_mem_maximalIdeal_pow_of_degree_lt (e.degree + 1) f (h _) e (by omega)

theorem lie_semisimplePart_eq_zero_of_lie_eq_zero [IsAlgClosed K] (A X₀ S N : 𝓓) (hA : ∀ f ∈ 𝔪, A f ∈ 𝔪) (hAX : ⁅A, X₀⁆ = 0)
    (hJ : IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap) : ⁅A, S⁆ = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply eq_zero_of_mem_maximalIdeal_pow_forall
  intro n
  obtain ⟨τX, τS, τN, hτX, hτS, hτN, hXSN, hss, hnil, hcSN⟩ := hJ.2 n
  have hAn := Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal A hA n
  haveI := Foliation.CodimOne.ClosedForms.mvPowerSeries_finiteDimensional_quotient_maximalIdeal_pow (K := K) (σ := σ) n
  set τA := PowerSeriesAdic.inducedQuotEnd (𝔪 ^ n) A.toLinearMap hAn with hτA
  have hcomAX : Commute τA τX := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Module.End.mul_apply]
    rw [hτX g, hτA, PowerSeriesAdic.inducedQuotEnd_mk, PowerSeriesAdic.inducedQuotEnd_mk, hτX]
    congr 1
    have := congrArg (fun D : 𝓓 => D g) hAX
    simp only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
    simpa using this
  have hmem : τS ∈ Algebra.adjoin K {τX} := SemisimplePartDerivation.semisimple_mem_adjoin_of_isNilpotent_sub τX τS hss
    (by rw [hXSN, add_sub_cancel_left]; exact hnil) (by rw [hXSN, add_sub_cancel_left]; exact hcSN)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hcomAS : Commute τA τS := by rw [← hp]; exact commute_aeval_right_of_commute _ _ hcomAX p
  have := LinearMap.congr_fun hcomAS.eq (Submodule.Quotient.mk f)
  simp only [Module.End.mul_apply] at this
  rw [hτS f, hτA, PowerSeriesAdic.inducedQuotEnd_mk, PowerSeriesAdic.inducedQuotEnd_mk, hτS] at this
  rw [Derivation.commutator_apply]
  exact (Submodule.Quotient.eq _).1 this

variable {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}

theorem linearPartMatrix_eq_zero_of_mem_maximalIdeal_smul {ι : Type*} [Fintype ι] {b : ι → 𝓓} (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪)
    (hb : IsBasisOfDerivationSubmodule K TT b) (Y : 𝓓) (hY : Y ∈ (𝔪 • TT : Submodule 𝓡 𝓓)) : linearPartMatrix K Y = 0 := by
  obtain ⟨c, hc, rfl⟩ := (Foliation.CodimOne.ClosedForms.mem_ideal_smul_iff_of_isBasisOfDerivationSubmodule hb 𝔪 Y).1 hY
  rw [linearPartMatrix_sum_smul_basis hm hb]
  exact Finset.sum_eq_zero fun k _ => by rw [(Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero _).1 (hc k), zero_smul]

theorem sum_smul_sum_smul_eq_vecMul {q : ℕ} (b : Fin q → 𝓓) (A : Matrix (Fin q) (Fin q) 𝓡) (e : Fin q → 𝓡) :
    ∑ j, e j • ∑ k, A j k • b k = ∑ k, Matrix.vecMul e A k • b k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  rfl

theorem isBasisOfDerivationSubmodule_of_sub_mem_maximalIdeal_smul {q : ℕ} {b Z : Fin q → 𝓓} (hb : IsBasisOfDerivationSubmodule K TT b)
    (hZ : ∀ j, Z j - b j ∈ (𝔪 • TT : Submodule 𝓡 𝓓)) :
    (∃ cm : Fin q → Fin q → 𝓡, (∀ j k, cm j k ∈ 𝔪) ∧ ∀ j, Z j = b j + ∑ k, cm j k • b k) ∧ IsBasisOfDerivationSubmodule K TT Z := by
  choose cm hcm heq using fun j => (Foliation.CodimOne.ClosedForms.mem_ideal_smul_iff_of_isBasisOfDerivationSubmodule hb 𝔪 _).1 (hZ j)
  have hZe : ∀ j, Z j = b j + ∑ k, cm j k • b k := fun j => by rw [← heq j]; abel
  refine ⟨⟨cm, hcm, hZe⟩, ?_⟩
  set A : Matrix (Fin q) (Fin q) 𝓡 := 1 + Matrix.of cm with hA
  have hZA : ∀ j, Z j = ∑ k, A j k • b k := by
    intro j
    rw [hZe j]
    simp only [hA, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, add_smul, Finset.sum_add_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hdet : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have : (MvPowerSeries.constantCoeff : 𝓡 →+* K).mapMatrix A = 1 := by
      ext j k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hA, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply, _root_.map_add]
      rw [(Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero _).1 (hcm j k), add_zero]
      split_ifs <;> simp
    rw [this, Matrix.det_one]; exact isUnit_one
  have hZT : ∀ j, Z j ∈ TT := fun j => by rw [hZA j]; exact Foliation.CodimOne.ClosedForms.sum_smul_mem_of_isBasisOfDerivationSubmodule hb _
  refine ⟨hZT, fun D hD => ?_⟩
  obtain ⟨c, hc, -⟩ := hb.2 D hD
  refine ⟨Matrix.vecMul c A⁻¹, ?_, fun e he => ?_⟩
  · show D = ∑ j, Matrix.vecMul c A⁻¹ j • Z j
    simp_rw [hZA]
    rw [sum_smul_sum_smul_eq_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).2 hdet |>
      fun h => by simpa [Matrix.isUnit_iff_isUnit_det] using h), Matrix.vecMul_one]
    exact hc
  · have h1 : D = ∑ k, Matrix.vecMul e A k • b k := by rw [he]; simp_rw [hZA]; rw [sum_smul_sum_smul_eq_vecMul]
    have h2 := (hb.2 D hD).unique hc h1
    rw [h2, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A (by simpa [Matrix.isUnit_iff_isUnit_det] using hdet),
      Matrix.vecMul_one]

theorem constantCoeff_pderiv (f : 𝓡) (k : σ) : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (R := K) k f) = MvPowerSeries.coeff (Finsupp.single k 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp

theorem isUnit_of_coord_eq_mul_X (z : σ → 𝓡) (hz : IsFormalCoordinateSystem z) (i : σ) (g : 𝓡) (hg : z i = g * MvPowerSeries.X i) : IsUnit g := by
  obtain ⟨-, hdet⟩ := (coordSystemIffJacobianInvertible K σ z).1 hz
  by_contra hu
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by
    rw [← Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hu
  apply hdet.ne_zero
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro k
  simp only [Matrix.of_apply, hg, Derivation.leibniz, smul_eq_mul, _root_.map_add, _root_.map_mul, hg0, constantCoeff_X]
  ring

theorem coord_mem_maximalIdeal (z : σ → 𝓡) (hz : IsFormalCoordinateSystem z) (i : σ) : z i ∈ 𝔪 :=
  (Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (((coordSystemIffJacobianInvertible K σ z).1 hz).1 i)

noncomputable def jacobianAtZero (z : σ → 𝓡) : Matrix σ σ K := fun i k => MvPowerSeries.coeff (Finsupp.single k 1) (z i)

theorem isUnit_det_jacobianAtZero (z : σ → 𝓡) (hz : IsFormalCoordinateSystem z) : IsUnit (jacobianAtZero z).det := by
  obtain ⟨-, hdet⟩ := (coordSystemIffJacobianInvertible K σ z).1 hz
  have : (Matrix.of fun i j => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (R := K) j (z i))) = jacobianAtZero z := by
    ext i k; simp [jacobianAtZero, constantCoeff_pderiv]
  rwa [this] at hdet

theorem jacobianAtZero_mul_linearPartMatrix (z : σ → 𝓡) (hz : IsFormalCoordinateSystem z) (S : 𝓓) (hS : ∀ f ∈ 𝔪, S f ∈ 𝔪) (w : σ → K)
    (hw : ∀ i, S (z i) = algebraMap K 𝓡 (w i) * z i) : jacobianAtZero z * linearPartMatrix K S = Matrix.diagonal w * jacobianAtZero z := by
  ext i k
  have h1 := congrFun (degreeOneCoeffs_derivation_apply S hS (z i) (coord_mem_maximalIdeal z hz i)) k
  rw [hw i, ← Algebra.smul_def] at h1
  simp only [degreeOneCoeffs, Matrix.vecMul, dotProduct, _root_.map_smul, smul_eq_mul] at h1
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [jacobianAtZero]
  exact h1.symm

theorem linearIndependent_weights_of_linearIndependent_linearPartMatrix {q : ℕ} (z : σ → 𝓡) (hz : IsFormalCoordinateSystem z) (S : Fin q → 𝓓) (hSm : ∀ j, ∀ f ∈ 𝔪, S j f ∈ 𝔪)
    (w : Fin q → σ → K) (hw : ∀ j i, S j (z i) = algebraMap K 𝓡 (w j i) * z i)
    (hli : LinearIndependent K (fun j => linearPartMatrix K (S j))) : LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  apply hli g
  have hd : ∑ j, g j • Matrix.diagonal (w j) = 0 := by
    ext a c
    have := congrFun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.zero_apply]
    split_ifs with hac
    · subst hac; simpa using this
    · simp
  have hJ := isUnit_det_jacobianAtZero z hz
  have key : jacobianAtZero z * ∑ j, g j • linearPartMatrix K (S j) = 0 := by
    rw [Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, jacobianAtZero_mul_linearPartMatrix z hz (S _) (hSm _) (w _) (hw _), ← Matrix.smul_mul]
    rw [← Finset.sum_mul, hd, Matrix.zero_mul]
  have := congrArg (fun M => (jacobianAtZero z)⁻¹ * M) key
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul, Matrix.mul_zero] at this
  exact this

end H

end Foliation.CodimOne.ClosedForms
