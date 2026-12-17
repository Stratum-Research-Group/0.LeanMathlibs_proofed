import Mathlib
import Foliation.CodimOne.ClosedForms.DerivationModuleAdicLimits
import Foliation.CodimOne.ClosedForms.FormalJordanDecomposition

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

section Lin

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

theorem X_mem_maximalIdeal (i : σ) : (MvPowerSeries.X i : 𝓡) ∈ 𝔪 := (Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (by simp)

theorem linearPartMatrix_add (D E : 𝓓) : linearPartMatrix K (D + E) = linearPartMatrix K D + linearPartMatrix K E := by
  ext i j; simp [linearPartMatrix]

theorem linearPartMatrix_sub (D E : 𝓓) : linearPartMatrix K (D - E) = linearPartMatrix K D - linearPartMatrix K E := by
  ext i j; simp [linearPartMatrix]

theorem linearPartMatrix_zero : linearPartMatrix K (0 : 𝓓) = 0 := by
  ext i j; simp [linearPartMatrix]

theorem linearPartMatrix_const_smul (c : K) (D : 𝓓) : linearPartMatrix K (c • D) = c • linearPartMatrix K D := by
  ext i j; simp [linearPartMatrix]

theorem linearPartMatrix_sum {ι : Type*} (s : Finset ι) (D : ι → 𝓓) : linearPartMatrix K (∑ k ∈ s, D k) = ∑ k ∈ s, linearPartMatrix K (D k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linearPartMatrix_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, linearPartMatrix_add, ih]

theorem linearPartMatrix_smul_of_apply_mem (f : 𝓡) (D : 𝓓) (hD : ∀ g, D g ∈ 𝔪) :
    linearPartMatrix K (f • D) = MvPowerSeries.constantCoeff f • linearPartMatrix K D := by
  ext i j
  simp only [linearPartMatrix, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, _root_.map_add, _root_.map_mul,
    Matrix.smul_apply]
  rw [(Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero _).1 (hD (MvPowerSeries.X i))]; ring

theorem degreeOneCoeffs_sub (a b : 𝓡) : degreeOneCoeffs (a - b) = degreeOneCoeffs a - degreeOneCoeffs b := by
  funext i; simp [degreeOneCoeffs]

theorem degreeOneCoeffs_add (a b : 𝓡) : degreeOneCoeffs (a + b) = degreeOneCoeffs a + degreeOneCoeffs b := by
  funext i; simp [degreeOneCoeffs]

theorem degreeOneCoeffs_smul (c : K) (a : 𝓡) : degreeOneCoeffs (c • a) = c • degreeOneCoeffs a := by
  funext i; simp [degreeOneCoeffs]

theorem degreeOneCoeffs_X (i : σ) : degreeOneCoeffs (MvPowerSeries.X i : 𝓡) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [degreeOneCoeffs, MvPowerSeries.coeff_X]
  · simp [degreeOneCoeffs, MvPowerSeries.coeff_X, Pi.single_apply, h, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]

theorem linearPartMatrix_lie (D E : 𝓓) (hD : ∀ f ∈ 𝔪, D f ∈ 𝔪) (hE : ∀ f ∈ 𝔪, E f ∈ 𝔪) :
    linearPartMatrix K ⁅D, E⁆ = linearPartMatrix K E * linearPartMatrix K D - linearPartMatrix K D * linearPartMatrix K E := by
  ext i j
  have h1 := congrFun (degreeOneCoeffs_derivation_apply D hD (E (MvPowerSeries.X i)) (hE _ (X_mem_maximalIdeal i))) j
  have h2 := congrFun (degreeOneCoeffs_derivation_apply E hE (D (MvPowerSeries.X i)) (hD _ (X_mem_maximalIdeal i))) j
  rw [linearPartMatrix_apply_eq_coeff, Derivation.commutator_apply, _root_.map_sub]
  simp only [degreeOneCoeffs] at h1 h2
  rw [h1, h2]
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.sub_apply, degreeOneCoeffs, linearPartMatrix_apply_eq_coeff]

theorem degreeOneCoeffs_aeval_apply (D : 𝓓) (hD : ∀ f ∈ 𝔪, D f ∈ 𝔪) (p : K[X]) (a : 𝓡) (ha : a ∈ 𝔪) :
    degreeOneCoeffs (Polynomial.aeval D.toLinearMap p a) = Matrix.vecMul (degreeOneCoeffs a) (Polynomial.aeval (linearPartMatrix K D) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, degreeOneCoeffs_add, hp, hq, Matrix.vecMul_add]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, degreeOneCoeffs_smul,
      Module.End.pow_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, _root_.one_mul, Matrix.vecMul_smul]
    congr 1
    simpa using degreeOneCoeffs_derivation_iterate D hD a ha n

theorem aeval_linearPartMatrix_eq_zero_of_apply_X_mem_sq (D : 𝓓) (hD : ∀ f ∈ 𝔪, D f ∈ 𝔪) (p : K[X])
    (h : ∀ i, Polynomial.aeval D.toLinearMap p (MvPowerSeries.X i) ∈ 𝔪 ^ 2) : Polynomial.aeval (linearPartMatrix K D) p = 0 := by
  ext i j
  have := congrFun (degreeOneCoeffs_aeval_apply D hD p (MvPowerSeries.X i) (X_mem_maximalIdeal i)) j
  rw [degreeOneCoeffs_eq_zero_of_mem_sq _ (h i), degreeOneCoeffs_X] at this
  have e : Matrix.vecMul (Pi.single i 1) (Polynomial.aeval (linearPartMatrix K D) p) j = Polynomial.aeval (linearPartMatrix K D) p i j := by
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← e, ← this]; rfl

theorem apply_mem_ideal_of_inducesOnQuotient {P : Ideal 𝓡} {T : 𝓡 → 𝓡} {τ : Module.End K (𝓡 ⧸ P)} (h : InducesOnQuotient K σ P T τ)
    (f : 𝓡) (hf : f ∈ P) : T f ∈ P := by
  have h1 := h f
  rw [(Submodule.Quotient.mk_eq_zero P).2 hf, _root_.map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero P).1 h1.symm

theorem inducesOnQuotient_aeval {P : Ideal 𝓡} (T : 𝓡 →ₗ[K] 𝓡) (τ : Module.End K (𝓡 ⧸ P)) (h : InducesOnQuotient K σ P T τ)
    (p : K[X]) : InducesOnQuotient K σ P (Polynomial.aeval T p) (Polynomial.aeval τ p) := by
  have hpow : ∀ n (m : 𝓡), (τ ^ n) (Submodule.Quotient.mk m) = Submodule.Quotient.mk ((T ^ n) m) := by
    intro n
    induction n with
    | zero => intro m; rfl
    | succ n ih => intro m; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m; rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq, Submodule.Quotient.mk_add]
  | monomial n c =>
    intro m
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, hpow, Submodule.Quotient.mk_smul]

theorem isSemisimplePartMatrix_linearPartMatrix [IsAlgClosed K] (X₀ S N : 𝓓)
    (hJ : IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap) (hSN : ⁅S, N⁆ = 0) :
    IsSemisimplePartMatrix K (linearPartMatrix K X₀) (linearPartMatrix K S) ∧ (∀ f ∈ 𝔪, S f ∈ 𝔪) ∧ (∀ f ∈ 𝔪, N f ∈ 𝔪) := by
  obtain ⟨τX, τS, τN, hτX, hτS, hτN, -, -, -, -⟩ := hJ.2 1
  have hSm : ∀ f ∈ 𝔪, S f ∈ 𝔪 := fun f hf => by
    simpa using apply_mem_ideal_of_inducesOnQuotient hτS f (by simpa using hf)
  have hNm : ∀ f ∈ 𝔪, N f ∈ 𝔪 := fun f hf => by
    simpa using apply_mem_ideal_of_inducesOnQuotient hτN f (by simpa using hf)
  refine ⟨?_, hSm, hNm⟩
  have hX : X₀ = S + N := Derivation.ext fun f => LinearMap.congr_fun hJ.1 f
  obtain ⟨τX2, τS2, τN2, -, hτS2, hτN2, -, hss, hnil, -⟩ := hJ.2 2
  haveI := Foliation.CodimOne.ClosedForms.mvPowerSeries_finiteDimensional_quotient_maximalIdeal_pow (K := K) (σ := σ) 2
  have hlX : linearPartMatrix K X₀ = linearPartMatrix K S + linearPartMatrix K N := by rw [hX, linearPartMatrix_add]
  have hcomm : Commute (linearPartMatrix K S) (linearPartMatrix K N) := by
    have h := linearPartMatrix_lie S N hSm hNm
    rw [hSN, linearPartMatrix_zero] at h
    exact (sub_eq_zero.1 h.symm).symm
  refine ⟨?_, ?_, ?_⟩
  ·
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hss.minpoly_squarefree ?_
    have hz : Polynomial.aeval (linearPartMatrix K S) (minpoly K τS2) = 0 := by
      apply aeval_linearPartMatrix_eq_zero_of_apply_X_mem_sq S hSm
      intro i
      have h1 := inducesOnQuotient_aeval S.toLinearMap τS2 hτS2 (minpoly K τS2) (MvPowerSeries.X i)
      rw [minpoly.aeval, LinearMap.zero_apply] at h1
      exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
    have e : Matrix.toLin' (linearPartMatrix K S) =
        (Matrix.toLinAlgEquiv' : Matrix σ σ K ≃ₐ[K] _).toAlgHom (linearPartMatrix K S) := rfl
    rw [e, Polynomial.aeval_algHom_apply, hz, _root_.map_zero]
  · rw [hlX, add_sub_cancel_left]
    obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    have := aeval_linearPartMatrix_eq_zero_of_apply_X_mem_sq N hNm (Polynomial.X ^ k) (fun i => by
      have h1 := inducesOnQuotient_aeval N.toLinearMap τN2 hτN2 (Polynomial.X ^ k) (MvPowerSeries.X i)
      rw [_root_.map_pow, aeval_X, hk, LinearMap.zero_apply] at h1
      exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm)
    simpa using this
  · rw [hlX]; exact (Commute.refl _).add_left hcomm.symm

theorem smul_lie_derivation (D Y : 𝓓) (a : 𝓡) : ⁅a • D, Y⁆ = a • ⁅D, Y⁆ - Y a • D := by
  refine Derivation.ext fun f => ?_
  simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

section Bracket

variable {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}
  {ι : Type*} [Fintype ι] {b : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)}

theorem linearPartMatrix_sum_smul_basis (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪) (hb : IsBasisOfDerivationSubmodule K TT b) (c : ι → 𝓡) :
    linearPartMatrix K (∑ k, c k • b k) = ∑ k, MvPowerSeries.constantCoeff (c k) • linearPartMatrix K (b k) := by
  rw [linearPartMatrix_sum]; exact Finset.sum_congr rfl fun k _ => linearPartMatrix_smul_of_apply_mem _ _ (hm _ (hb.1 k))

theorem lie_basis_mem_maximalIdeal_smul (hinv : ∀ D : 𝓓, D ∈ TT → ∀ E : 𝓓, E ∈ TT → ⁅D, E⁆ ∈ TT) (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪)
    (hb : IsBasisOfDerivationSubmodule K TT b) (hli : LinearIndependent K (fun j => linearPartMatrix K (b j)))
    (hc : ∀ i j, Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j))) (i j : ι) : ⁅b i, b j⁆ ∈ (𝔪 • TT : Submodule 𝓡 𝓓) := by
  obtain ⟨c, hc', -⟩ := hb.2 _ (hinv _ (hb.1 i) _ (hb.1 j))
  have hl : linearPartMatrix K ⁅b i, b j⁆ = 0 := by
    rw [linearPartMatrix_lie _ _ (fun f _ => hm _ (hb.1 i) f) (fun f _ => hm _ (hb.1 j) f), (hc i j).eq, sub_self]
  rw [hc', linearPartMatrix_sum_smul_basis hm hb] at hl
  have h0 := Fintype.linearIndependent_iff.1 hli _ hl
  rw [hc']
  exact (Foliation.CodimOne.ClosedForms.mem_ideal_smul_iff_of_isBasisOfDerivationSubmodule hb 𝔪 _).2 ⟨c, fun k => (Foliation.CodimOne.ClosedForms.mvPowerSeries_mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (h0 k), rfl⟩

theorem lie_mem_maximalIdeal_smul (hinv : ∀ D : 𝓓, D ∈ TT → ∀ E : 𝓓, E ∈ TT → ⁅D, E⁆ ∈ TT) (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪)
    (hb : IsBasisOfDerivationSubmodule K TT b) (hli : LinearIndependent K (fun j => linearPartMatrix K (b j)))
    (hc : ∀ i j, Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j))) (X₀ : 𝓓) (hX : X₀ ∈ TT) (Y : 𝓓) (hY : Y ∈ TT) :
    ⁅X₀, Y⁆ ∈ (𝔪 • TT : Submodule 𝓡 𝓓) := by
  have h1 : ∀ i, ⁅b i, Y⁆ ∈ (𝔪 • TT : Submodule 𝓡 𝓓) := by
    intro i
    obtain ⟨g, hg, -⟩ := hb.2 Y hY
    rw [hg, lie_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Foliation.CodimOne.ClosedForms.derivation_lie_smul_eq_apply_smul_add]
    exact add_mem (Submodule.smul_mem_smul (hm _ (hb.1 i) _) (hb.1 j))
      (Submodule.smul_mem _ _ (lie_basis_mem_maximalIdeal_smul hinv hm hb hli hc i j))
  obtain ⟨f, hf, -⟩ := hb.2 X₀ hX
  rw [hf, sum_lie]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_lie_derivation]
  exact sub_mem (Submodule.smul_mem _ _ (h1 i)) (Submodule.smul_mem_smul (hm _ hY _) (hb.1 i))

end Bracket

end Lin

end Foliation.CodimOne.ClosedForms
