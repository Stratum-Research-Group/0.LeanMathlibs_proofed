import Mathlib
import Foliation.AllRanks.Local.IndEtale.StandardFacts
import Foliation.AllRanks.Local.GoodLocus.NilpotentMemberAlgClosed
namespace Foliation.AllRanks.Local.LieAndTame end Foliation.AllRanks.Local.LieAndTame

universe u v w

namespace Foliation.AllRanks.Local.IndEtale

open MvPolynomial

def _root_.Foliation.AllRanks.Local.LieAndTame.NoNilpotentCombinationOfAlgClosed : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (Ω : Type v) [Field Ω] [Algebra k₀ Ω] [IsAlgClosed Ω] (m N : ℕ)
    (A : Fin m → Matrix (Fin N) (Fin N) k₀),
    (∀ c : Fin m → Ω, IsNilpotent (∑ i, c i • (A i).map (algebraMap k₀ Ω)) → c = 0) →
    ∀ (k₁ : Type w) [Field k₁] [Algebra k₀ k₁] (c : Fin m → k₁),
      IsNilpotent (∑ i, c i • (A i).map (algebraMap k₀ k₁)) → c = 0

section Aux

variable {k₀ : Type u} [Field k₀]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.map_sum_smul_map_of_isScalarTower {k₁ : Type v} [Field k₁] [Algebra k₀ k₁] {L : Type w} [Field L] [Algebra k₀ L]
    [Algebra k₁ L] [IsScalarTower k₀ k₁ L] {m N : ℕ} (A : Fin m → Matrix (Fin N) (Fin N) k₀) (c : Fin m → k₁) :
    (∑ i, c i • (A i).map (algebraMap k₀ k₁)).map (algebraMap k₁ L) =
      ∑ i, (algebraMap k₁ L (c i)) • (A i).map (algebraMap k₀ L) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    IsScalarTower.algebraMap_apply k₀ k₁ L]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.isNilpotent_sum_smul_map_of_isScalarTower {k₁ : Type v} [Field k₁] [Algebra k₀ k₁] {L : Type w} [Field L] [Algebra k₀ L]
    [Algebra k₁ L] [IsScalarTower k₀ k₁ L] {m N : ℕ} (A : Fin m → Matrix (Fin N) (Fin N) k₀) (c : Fin m → k₁)
    (h : IsNilpotent (∑ i, c i • (A i).map (algebraMap k₀ k₁))) :
    IsNilpotent (∑ i, (algebraMap k₁ L (c i)) • (A i).map (algebraMap k₀ L)) := by
  rw [← LieAndTame.map_sum_smul_map_of_isScalarTower]
  exact h.map (algebraMap k₁ L).mapMatrix

noncomputable def _root_.Foliation.AllRanks.Local.LieAndTame.nilpotentEntryIdeal (m N : ℕ) (A : Fin m → Matrix (Fin N) (Fin N) k₀) (a b : Fin N) :
    Ideal (MvPolynomial (Fin m) k₀) :=
  Ideal.span ({p | ∃ a' b', p = (GoodLocus.genericMatrixCombination m N A ^ N) a' b'} ∪ {GoodLocus.genericMatrixCombination m N A a b - 1})

theorem _root_.Foliation.AllRanks.Local.LieAndTame.nilpotentEntryIdeal_ne_top {F : Type v} [Field F] [Algebra k₀ F] {m N : ℕ} (A : Fin m → Matrix (Fin N) (Fin N) k₀)
    (c : Fin m → F) (a b : Fin N) (hN : IsNilpotent (∑ j, c j • (A j).map (algebraMap k₀ F)))
    (hab : (∑ j, c j • (A j).map (algebraMap k₀ F)) a b ≠ 0) : LieAndTame.nilpotentEntryIdeal m N A a b ≠ ⊤ := by
  set S := ∑ j, c j • (A j).map (algebraMap k₀ F) with hS
  let w : Fin m → F := (S a b)⁻¹ • c
  have hw : (∑ j, w j • (A j).map (algebraMap k₀ F)) = (S a b)⁻¹ • S := by
    simp only [w, hS, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  have hNw : IsNilpotent (∑ j, w j • (A j).map (algebraMap k₀ F)) := by
    rw [hw]; exact hN.smul _
  have hpow := GoodLocus.matrix_pow_card_eq_zero_of_isNilpotent hNw
  have hzero : ∀ p ∈ LieAndTame.nilpotentEntryIdeal m N A a b, aeval w p = 0 := by
    intro p hp
    refine Submodule.span_induction (p := fun p _ => aeval w p = 0) ?_ ?_ ?_ ?_ hp
    · rintro q (⟨a', b', rfl⟩ | hq)
      · have := congrArg (fun M => M a' b') (GoodLocus.genericMatrixCombination_pow_map m N A w)
        simp only [Matrix.map_apply] at this
        rw [this, hpow]; rfl
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        have := congrArg (fun M => M a b) (GoodLocus.genericMatrixCombination_map m N A w)
        simp only [Matrix.map_apply] at this
        rw [map_sub, this, hw, map_one, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ hab, sub_self]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro r x _ hx; simp [hx]
  intro htop
  have := hzero 1 (by rw [htop]; trivial)
  simp at this

theorem _root_.Foliation.AllRanks.Local.LieAndTame.exists_nilpotent_combination_entry_eq_one (Ω : Type v) [Field Ω] [Algebra k₀ Ω] [IsAlgClosed Ω] {m N : ℕ}
    (A : Fin m → Matrix (Fin N) (Fin N) k₀) (a b : Fin N) (hI : LieAndTame.nilpotentEntryIdeal m N A a b ≠ ⊤) :
    ∃ w : Fin m → Ω, IsNilpotent (∑ j, w j • (A j).map (algebraMap k₀ Ω)) ∧
      (∑ j, w j • (A j).map (algebraMap k₀ Ω)) a b = 1 := by
  have hne : (zeroLocus Ω (LieAndTame.nilpotentEntryIdeal m N A a b)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := vanishingIdeal_zeroLocus_eq_radical (K := Ω) (LieAndTame.nilpotentEntryIdeal m N A a b)
    rw [h, vanishingIdeal_empty] at h1
    exact hI (Ideal.radical_eq_top.mp h1.symm)
  obtain ⟨w, hw⟩ := hne
  rw [mem_zeroLocus_iff] at hw
  refine ⟨w, ⟨N, ?_⟩, ?_⟩
  · rw [← GoodLocus.genericMatrixCombination_pow_map]
    ext a' b'
    simp only [Matrix.map_apply, Matrix.zero_apply]
    exact hw _ (Ideal.subset_span (Or.inl ⟨a', b', rfl⟩))
  · have h1 := hw (GoodLocus.genericMatrixCombination m N A a b - 1) (Ideal.subset_span (Or.inr rfl))
    rw [map_sub, map_one, sub_eq_zero] at h1
    have := congrArg (fun M => M a b) (GoodLocus.genericMatrixCombination_map m N A w)
    simp only [Matrix.map_apply] at this
    rw [← this]; exact h1

end Aux

theorem _root_.Foliation.AllRanks.Local.LieAndTame.noNilpotentCombinationOfAlgClosed : LieAndTame.NoNilpotentCombinationOfAlgClosed.{u, v, w} := by
  intro k₀ _ Ω _ _ _ m N A hΩ k₁ _ _ c hN
  by_contra hc
  let L1 := AlgebraicClosure k₁
  have hN1 := LieAndTame.isNilpotent_sum_smul_map_of_isScalarTower (L := L1) A c hN
  have hc1 : (fun i => algebraMap k₁ L1 (c i)) ≠ 0 := by
    intro h0; apply hc; funext i
    have := congrFun h0 i
    simpa using this
  obtain ⟨i, hi⟩ := (GoodLocus.exists_nonzero_nilpotent_combination_iff L1 m N A).mp ⟨_, hc1, hN1⟩
  obtain ⟨v, hv, hvN⟩ := (GoodLocus.exists_nonzero_nilpotent_combination_iff Ω m N A).mpr ⟨i, hi⟩
  exact hv (hΩ v hvN)

theorem _root_.Foliation.AllRanks.Local.LieAndTame.eq_zero_of_isNilpotent_sum_smul_of_algebraicClosure : NoNilpotentCombinationBaseChange.{u, v} := by
  intro k₀ _ m N A hbar k₁ _ _ c hN
  by_contra hS
  obtain ⟨a, b, hab⟩ : ∃ a b, (∑ i, c i • (A i).map (algebraMap k₀ k₁)) a b ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact hS (Matrix.ext h)
  have hI := LieAndTame.nilpotentEntryIdeal_ne_top A c a b hN hab
  obtain ⟨w, hwN, hw1⟩ := LieAndTame.exists_nilpotent_combination_entry_eq_one (AlgebraicClosure k₀) A a b hI
  have h0 := hbar w hwN
  rw [h0] at hw1
  exact zero_ne_one hw1

end Foliation.AllRanks.Local.IndEtale
