import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltValuationBound
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma isRestricted_add {g k : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g)
    (hk : IsRestricted V k) :
    IsRestricted V (g + k) := by
  intro ϖ hϖ hv m
  refine ((hg ϖ hϖ hv m).union (hk ϖ hϖ hv m)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hI ⊢
  by_contra hc
  push Not at hc
  exact hI (by rw [map_add]; exact add_mem hc.1 hc.2)

lemma isRestricted_neg {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g) :
    IsRestricted V (-g) := by
  intro ϖ hϖ hv m
  refine (hg ϖ hϖ hv m).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, map_neg, neg_mem_iff] at hI ⊢
  exact hI

lemma isRestricted_sub {g k : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g)
    (hk : IsRestricted V k) :
    IsRestricted V (g - k) := by
  rw [sub_eq_add_neg]
  exact isRestricted_add V hg (isRestricted_neg V hk)

lemma isRestricted_mul {g k : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g)
    (hk : IsRestricted V k) :
    IsRestricted V (g * k) := by
  classical
  intro ϖ hϖ hv m
  refine ((hg ϖ hϖ hv m).image2 (· + ·) (hk ϖ hϖ hv m)).subset ?_
  intro I hI
  by_contra hc
  apply hI
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ (fun x hx => ?_)
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : MvPowerSeries.coeff x.1 g ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m
  · exact Ideal.mul_mem_right _ _ h1
  by_cases h2 : MvPowerSeries.coeff x.2 k ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m
  · exact Ideal.mul_mem_left _ _ h2
  exact absurd ⟨x.1, h1, x.2, h2, hx⟩ hc

lemma isRestricted_algebraMap (x : WittVector p O) :
    IsRestricted V (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) := by
  classical
  intro ϖ hϖ hv m
  refine (Set.finite_singleton (0 : Fin n →₀ ℕ)).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hI ⊢
  by_contra hc
  apply hI
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    MvPowerSeries.coeff_C, if_neg hc]
  exact zero_mem _

lemma isRestricted_zero : IsRestricted V (0 : MvPowerSeries (Fin n) (WittVector p O)) := by
  simpa using isRestricted_algebraMap V (n := n) 0

noncomputable def idealPPowTeichmuller (ϖ : O) (m : ℕ) : Ideal (WittVector p O) :=
  Ideal.span {(p : WittVector p O) ^ m, WittVector.teichmuller p ϖ}

lemma span_pow_le_idealPPowTeichmuller (ϖ : O) (m : ℕ) :
    (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O))) ^ m
      ≤ idealPPowTeichmuller ϖ m := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, idealPPowTeichmuller, pow_zero]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  | succ m ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono_left ih) ?_
    rw [idealPPowTeichmuller, Ideal.span_mul_span']
    apply Ideal.span_le.2
    have hT : WittVector.teichmuller p ϖ ∈ idealPPowTeichmuller ϖ (m + 1) := Ideal.subset_span (by simp)
    have hP : (p : WittVector p O) ^ (m + 1) ∈ idealPPowTeichmuller ϖ (m + 1) := Ideal.subset_span (by simp)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · show (p : WittVector p O) ^ m * p ∈ idealPPowTeichmuller ϖ (m + 1)
      rw [← pow_succ]
      exact hP
    · exact Ideal.mul_mem_left _ _ hT
    · exact Ideal.mul_mem_right _ _ hT
    · exact Ideal.mul_mem_right _ _ hT

lemma idealPPowTeichmuller_pow_le_span_pow (ϖ : O) (m : ℕ) :
    idealPPowTeichmuller (ϖ ^ m) m ≤
      (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} :
        Set (WittVector p O))) ^ m := by
  apply Ideal.span_le.2
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m
  · rw [map_pow]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m

def IsRestrictedMod (g : MvPowerSeries (Fin n) (WittVector p O)) : Prop :=
  ∀ ϖ : O, ϖ ≠ 0 → V.v ϖ < 1 → ∀ m : ℕ, {I | MvPowerSeries.coeff I g ∉ idealPPowTeichmuller ϖ m}.Finite

lemma isRestrictedMod_of_isRestricted {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestricted V g) :
    IsRestrictedMod V g := by
  intro ϖ hϖ hv m
  refine (hg ϖ hϖ hv m).subset ?_
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  exact fun h => hI (span_pow_le_idealPPowTeichmuller ϖ m h)

lemma isRestricted_of_isRestrictedMod {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : IsRestrictedMod V g) :
    IsRestricted V g := by
  have := UntiltDomain.isDomain V
  intro ϖ hϖ hv m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Ideal.one_eq_top]
  · have h1 : ϖ ^ m ≠ 0 := pow_ne_zero _ hϖ
    have h2 : V.v (ϖ ^ m) < 1 := by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hv hm.ne'
    refine (hg _ h1 h2 m).subset ?_
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI ⊢
    exact fun h => hI (idealPPowTeichmuller_pow_le_span_pow ϖ m h)

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
