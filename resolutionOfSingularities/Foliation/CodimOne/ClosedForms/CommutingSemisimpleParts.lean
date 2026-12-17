import Mathlib
import Foliation.CodimOne.ClosedForms.ProductsOfNilpotentParts

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

section Mat

variable {K : Type u} [Field K] [IsAlgClosed K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem isSemisimplePartMatrix_unique (M S S' : Matrix σ σ K) (h1 : IsSemisimplePartMatrix K M S) (h2 : IsSemisimplePartMatrix K M S') : S = S' := by
  set f := (Matrix.toLinAlgEquiv' : Matrix σ σ K ≃ₐ[K] Module.End K (σ → K)) with hf
  have e1 : ∀ A, Matrix.toLin' A = f A := fun A => rfl
  obtain ⟨hs1, hn1, hc1⟩ := h1
  obtain ⟨hs2, hn2, hc2⟩ := h2
  rw [e1] at hs1 hs2
  have hn1' : IsNilpotent (f M - f S) := by rw [← _root_.map_sub]; exact hn1.map f
  have hn2' : IsNilpotent (f M - f S') := by rw [← _root_.map_sub]; exact hn2.map f
  have hc1' : Commute (f S) (f M - f S) := ((hc1.map f).symm).sub_right (Commute.refl _)
  have hc2' : Commute (f S') (f M - f S') := ((hc2.map f).symm).sub_right (Commute.refl _)
  exact f.injective (SemisimplePartDerivation.semisimple_unique_of_isNilpotent_sub (f M) (f S) (f S') hs1 hn1' hc1' hs2 hn2' hc2')

theorem exists_aeval_eq_of_isSemisimplePartMatrix (M S : Matrix σ σ K) (h : IsSemisimplePartMatrix K M S) : ∃ p : K[X], S = Polynomial.aeval M p := by
  set f := (Matrix.toLinAlgEquiv' : Matrix σ σ K ≃ₐ[K] Module.End K (σ → K)) with hf
  obtain ⟨hs, hn, hc⟩ := h
  have hn' : IsNilpotent (f M - f S) := by rw [← _root_.map_sub]; exact hn.map f
  have hc' : Commute (f S) (f M - f S) := ((hc.map f).symm).sub_right (Commute.refl _)
  have hmem := SemisimplePartDerivation.semisimple_mem_adjoin_of_isNilpotent_sub (f M) (f S) hs hn' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, f.injective ?_⟩
  rw [← hp]
  exact Polynomial.aeval_algHom_apply f.toAlgHom M p

end Mat

section Constr

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

variable {TT : Submodule (MvPowerSeries σ K) (Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))}

theorem apply_mem_pow_succ_of_mem_maximalIdeal_smul (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪) (Y : 𝓓) (hY : Y ∈ (𝔪 • TT : Submodule 𝓡 𝓓)) (d : ℕ) :
    ∀ f ∈ 𝔪 ^ d, Y f ∈ 𝔪 ^ (d + 1) := by
  intro f hf
  refine Submodule.smul_induction_on hY ?_ ?_
  · intro r hr Y' hY'
    rw [Derivation.smul_apply, smul_eq_mul, pow_succ, mul_comm r]
    exact Ideal.mul_mem_mul (Foliation.CodimOne.ClosedForms.derivation_apply_mem_maximalIdeal_pow_of_apply_mem_maximalIdeal Y' (fun g _ => hm Y' hY' g) d f hf) hr
  · intro x y hx hy
    rw [Derivation.add_apply]; exact add_mem hx hy

theorem exists_commuting_semisimpleParts [IsAlgClosed K] [CharZero K] {q : ℕ} {b : Fin q → 𝓓}
    (hinv : ∀ D : 𝓓, D ∈ TT → ∀ E : 𝓓, E ∈ TT → ⁅D, E⁆ ∈ TT) (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪)
    (hb : IsBasisOfDerivationSubmodule K TT b) (hli : LinearIndependent K (fun j => linearPartMatrix K (b j)))
    (hc : ∀ i j, Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j))) :
    ∀ (m : ℕ) (hmq : m ≤ q), ∃ Y S N : Fin m → 𝓓, (∀ j, Y j ∈ TT) ∧
      (∀ j, Y j - b (Fin.castLE hmq j) ∈ (𝔪 • TT : Submodule 𝓡 𝓓)) ∧
      (∀ j, IsAdicJordanDecomposition K (Y j).toLinearMap (S j).toLinearMap (N j).toLinearMap) ∧ (∀ j, ⁅S j, N j⁆ = 0) ∧
      (∀ i j, ⁅S i, S j⁆ = 0) ∧ (∀ j, IsAdicSemisimpleOnSubmodule TT (S j)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | succ m ih =>
    intro hmq
    obtain ⟨Y, S, N, hYT, hYb, hJ, hSN, hScomm, hgood⟩ := ih (Nat.le_of_succ_le hmq)
    obtain ⟨Yn, hYnT, hYnS, hYnb⟩ := exists_lie_eq_zero_lift hb S hgood hScomm (b ⟨m, hmq⟩) (hb.1 _)
    have hYnm : ∀ f ∈ 𝔪, Yn f ∈ 𝔪 := fun f _ => hm Yn hYnT f
    obtain ⟨⟨Sn, Nn, hJn, hSNn⟩, -⟩ := (derivation_jordanDecomposition.{u, v, 0} K σ Yn hYnm).1
    have hSm : ∀ i, ∀ f ∈ 𝔪, S i f ∈ 𝔪 := fun i => (isSemisimplePartMatrix_linearPartMatrix _ _ _ (hJ i) (hSN i)).2.1
    have hSSn : ∀ i, ⁅S i, Sn⁆ = 0 := fun i => lie_semisimplePart_eq_zero_of_lie_eq_zero (S i) Yn Sn Nn (hSm i) (hYnS i) hJn
    have hgn : IsAdicSemisimpleOnSubmodule TT Sn := isAdicSemisimpleOnSubmodule_of_adicJordan hinv hm hb hli hc Yn hYnT Sn Nn hJn
    refine ⟨Fin.snoc (α := fun _ => 𝓓) Y Yn, Fin.snoc (α := fun _ => 𝓓) S Sn, Fin.snoc (α := fun _ => 𝓓) N Nn,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hYnT
      | cast j => simpa using hYT j
    · intro j
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        have : Fin.castLE hmq (Fin.last m) = ⟨m, hmq⟩ := Fin.ext rfl
        rw [this]; exact hYnb
      | cast j =>
        simp only [Fin.snoc_castSucc]
        have : Fin.castLE hmq (Fin.castSucc j) = Fin.castLE (Nat.le_of_succ_le hmq) j := Fin.ext rfl
        rw [this]; exact hYb j
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hJn
      | cast j => simpa using hJ j
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hSNn
      | cast j => simpa using hSN j
    · intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [← lie_skew, hSSn j, neg_zero]
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact hSSn i
        | cast j => simpa using hScomm i j
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hgn
      | cast j => simpa using hgood j

end Constr

end Foliation.CodimOne.ClosedForms
