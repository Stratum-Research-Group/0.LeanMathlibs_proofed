import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.IntegralSandwich
import Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity.LocalRings
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation IsLocalization.Away

theorem isIntegral_mul_of_mem_integralClosureIdeal {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (S : Subalgebra A L) (w : L) (J : Ideal A)
    (hw : ∀ m, ∀ c ∈ J ^ m, algebraMap A L c * w ^ m ∈ S) (b : A) (hb : b ∈ integralClosureOfIdeal J) :
    IsIntegral S (algebraMap A L b * w) := by
  obtain ⟨n, c, _, hc, hb⟩ := hb
  let s : ℕ → S := fun i => ⟨algebraMap A L (c (n - i)) * w ^ (n - i), hw _ _ (hc _)⟩
  refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (s i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap S L (s i) * (algebraMap A L b * w) ^ i) n]
  have h0 := congrArg (fun t => algebraMap A L t * w ^ n) hb
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, zero_mul, add_mul, Finset.sum_mul] at h0
  rw [← h0, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Finset.mem_range.mp hi).le
  show algebraMap A L (c (n - i)) * w ^ (n - i) * (algebraMap A L b * w) ^ i = _
  calc _ = algebraMap A L (c (n - i)) * algebraMap A L b ^ i * (w ^ (n - i) * w ^ i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi']

variable {A : Type u} [CommRing A]

private theorem algebraMap_mul_invSelf_pow_mem_of_forall (I : Ideal A) (j : A) (B : Subalgebra A (Localization.Away j))
    (hB : ∀ x ∈ I, algebraMap A (Localization.Away j) x * invSelf j ∈ B) :
    ∀ m, ∀ c ∈ I ^ m, algebraMap A (Localization.Away j) c * invSelf j ^ m ∈ B := by
  intro m
  induction m with
  | zero =>
    intro c _
    rw [pow_zero, mul_one]
    exact B.algebraMap_mem c
  | succ m ih =>
    intro c hc
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro r hr s hs
      have h := B.mul_mem (ih r hr) (hB s hs)
      convert h using 1
      rw [map_mul, pow_succ]
      ring
    · intro x y hx hy
      rw [map_add, add_mul]
      exact B.add_mem hx hy

theorem generator_div_mem_normalizedChart (JA J₂ : Ideal A) (j : A) (hJ2 : (J₂ : Set A) ⊆ integralClosureOfIdeal JA) {x : A} (hx : x ∈ J₂) :
    algebraMap A (Localization.Away j) x * invSelf j ∈ normalizedBlowupChart JA j := by
  show _ ∈ Subalgebra.restrictScalars A (integralClosure (FormalTubes.blowupChart JA j) (Localization.Away j))
  refine (Subalgebra.mem_restrictScalars _).2 ?_
  exact isIntegral_mul_of_mem_integralClosureIdeal (FormalTubes.blowupChart JA j) (invSelf j) JA
    (algebraMap_mul_invSelf_pow_mem_of_forall JA j _ fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) x (hJ2 hx)

theorem pow_generator_div_mem_normalizedChart (JA J₂ : Ideal A) (j : A) (hJ2 : (J₂ : Set A) ⊆ integralClosureOfIdeal JA) (e : ℕ) {β : A}
    (hβ : β ∈ J₂ ^ e) : algebraMap A (Localization.Away j) β * invSelf j ^ e ∈ normalizedBlowupChart JA j := by
  exact algebraMap_mul_invSelf_pow_mem_of_forall J₂ j _
    (fun y hy => generator_div_mem_normalizedChart JA J₂ j hJ2 hy) e β hβ

theorem exists_generator_notMem_prime (JA J₂ : Ideal A) (j : A) (hJ2 : (J₂ : Set A) ⊆ integralClosureOfIdeal JA) (hj : j ∈ integralClosureOfIdeal J₂)
    (Q : Ideal (normalizedBlowupChart JA j)) [Q.IsPrime] :
    ∃ (x : A) (hx : x ∈ J₂), (⟨_, generator_div_mem_normalizedChart JA J₂ j hJ2 hx⟩ : normalizedBlowupChart JA j) ∉ Q := by
  by_contra hcon
  push Not at hcon
  have hQ : ∀ e, 1 ≤ e → ∀ β ∈ J₂ ^ e,
      ∃ h : algebraMap A (Localization.Away j) β * invSelf j ^ e ∈ normalizedBlowupChart JA j,
        (⟨_, h⟩ : normalizedBlowupChart JA j) ∈ Q := by
    intro e he
    induction e, he using Nat.le_induction with
    | base =>
      intro β hβ
      rw [pow_one] at hβ
      have h0 := generator_div_mem_normalizedChart JA J₂ j hJ2 hβ
      have hmem : algebraMap A (Localization.Away j) β * invSelf j ^ 1 ∈ normalizedBlowupChart JA j := by
        rw [pow_one]; exact h0
      refine ⟨hmem, ?_⟩
      have heq : (⟨_, hmem⟩ : normalizedBlowupChart JA j) = ⟨_, h0⟩ := Subtype.ext (by simp only [pow_one])
      rw [heq]
      exact hcon β hβ
    | succ e _ ih =>
      intro β hβ
      rw [pow_succ] at hβ
      refine Submodule.mul_induction_on hβ ?_ ?_
      · intro r hr s hs
        obtain ⟨h1, q1⟩ := ih r hr
        have h2 := generator_div_mem_normalizedChart JA J₂ j hJ2 hs
        have hmem : algebraMap A (Localization.Away j) (r * s) * invSelf j ^ (e + 1) ∈ normalizedBlowupChart JA j := by
          have := (normalizedBlowupChart JA j).mul_mem h1 h2
          convert this using 1
          rw [map_mul, pow_succ]
          ring
        refine ⟨hmem, ?_⟩
        have heq : (⟨_, hmem⟩ : normalizedBlowupChart JA j) = ⟨_, h1⟩ * ⟨_, h2⟩ := by
          apply Subtype.ext
          show algebraMap A (Localization.Away j) (r * s) * invSelf j ^ (e + 1) =
            algebraMap A (Localization.Away j) r * invSelf j ^ e * (algebraMap A (Localization.Away j) s * invSelf j)
          rw [map_mul, pow_succ]
          ring
        rw [heq]
        exact Q.mul_mem_right _ q1
      · rintro x y ⟨hx, qx⟩ ⟨hy, qy⟩
        have hmem : algebraMap A (Localization.Away j) (x + y) * invSelf j ^ (e + 1) ∈ normalizedBlowupChart JA j := by
          rw [map_add, add_mul]
          exact add_mem hx hy
        refine ⟨hmem, ?_⟩
        have heq : (⟨_, hmem⟩ : normalizedBlowupChart JA j) = ⟨_, hx⟩ + ⟨_, hy⟩ := by
          apply Subtype.ext
          show algebraMap A (Localization.Away j) (x + y) * invSelf j ^ (e + 1) =
            algebraMap A (Localization.Away j) x * invSelf j ^ (e + 1) +
              algebraMap A (Localization.Away j) y * invSelf j ^ (e + 1)
          rw [map_add, add_mul]
        rw [heq]
        exact Q.add_mem qx qy
  obtain ⟨n, c, _, hc, hb⟩ := hj
  let y : ℕ → normalizedBlowupChart JA j := fun i =>
    ⟨_, pow_generator_div_mem_normalizedChart JA J₂ j hJ2 (n - i) (hc (n - i))⟩
  have hyQ : ∀ i ∈ Finset.range n, y i ∈ Q := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨_, hq⟩ := hQ (n - i) (by omega) (c (n - i)) (hc (n - i))
    exact hq
  have hval : (normalizedBlowupChart JA j).val (1 + ∑ i ∈ Finset.range n, y i) = 0 := by
    rw [map_add, map_one, map_sum]
    show (1 : Localization.Away j) + ∑ i ∈ Finset.range n,
      algebraMap A (Localization.Away j) (c (n - i)) * invSelf j ^ (n - i) = 0
    have h0 := congrArg (fun t => algebraMap A (Localization.Away j) t * invSelf j ^ n) hb
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, zero_mul, add_mul, Finset.sum_mul] at h0
    rw [← h0]
    congr 1
    · rw [← mul_pow, mul_invSelf, one_pow]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := (Finset.mem_range.mp hi).le
      calc _ = algebraMap A (Localization.Away j) (c (n - i)) * invSelf j ^ (n - i) *
            (algebraMap A (Localization.Away j) j * invSelf j) ^ i := by
            rw [mul_invSelf, one_pow, mul_one]
        _ = algebraMap A (Localization.Away j) (c (n - i)) * algebraMap A (Localization.Away j) j ^ i *
            (invSelf j ^ (n - i) * invSelf j ^ i) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi']
  have hsum : (1 : normalizedBlowupChart JA j) + ∑ i ∈ Finset.range n, y i = 0 :=
    Subtype.val_injective (by exact hval)
  have h1 : (1 : normalizedBlowupChart JA j) ∈ Q := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem (sum_mem hyQ)
  exact (inferInstance : Q.IsPrime).ne_top ((Ideal.eq_top_iff_one Q).mpr h1)

end Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup
