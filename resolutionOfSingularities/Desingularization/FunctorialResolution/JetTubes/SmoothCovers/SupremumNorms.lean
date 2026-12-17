import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ]

theorem bddAbove_norms (z : R →ₐ[k] HahnRing κ) (S : Set R) : BddAbove ((fun a => hahnNorm (z a)) '' S) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_le_one _

theorem supNorm_nonneg (z : R →ₐ[k] HahnRing κ) (S : Set R) : 0 ≤ setNorm z S := by
  rw [setNorm.eq_1]
  apply Real.sSup_nonneg
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_nonneg _

theorem le_supNorm (z : R →ₐ[k] HahnRing κ) {S : Set R} {a : R} (ha : a ∈ S) : hahnNorm (z a) ≤ setNorm z S := by
  rw [setNorm.eq_1]
  exact le_csSup (bddAbove_norms z S) ⟨a, ha, rfl⟩

theorem supNorm_le (z : R →ₐ[k] HahnRing κ) {S : Set R} {M : ℝ} (hM : 0 ≤ M) (h : ∀ a ∈ S, hahnNorm (z a) ≤ M) :
    setNorm z S ≤ M := by
  rw [setNorm.eq_1]
  apply Real.sSup_le _ hM
  rintro _ ⟨a, haS, rfl⟩
  exact h a haS

theorem supNorm_mono (z : R →ₐ[k] HahnRing κ) {S S' : Set R} (h : S ⊆ S') : setNorm z S ≤ setNorm z S' := by
  exact supNorm_le z (supNorm_nonneg z S') fun a ha => le_supNorm z (h ha)

theorem supNorm_span (z : R →ₐ[k] HahnRing κ) (S : Set R) : setNorm z (Ideal.span S : Set R) = setNorm z S := by
  refine le_antisymm ?_ (supNorm_mono z Ideal.subset_span)
  refine supNorm_le z (supNorm_nonneg z S) fun a ha => ?_
  induction ha using Submodule.span_induction with
  | mem x hx => exact le_supNorm z hx
  | zero => rw [map_zero, hahnNorm_zero]; exact supNorm_nonneg z S
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (hahnNorm_add_le_max _ _).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans hx

theorem norm_eval_pow (z : R →ₐ[k] HahnRing κ) (a : R) (d : ℕ) : hahnNorm (z (a ^ d)) = hahnNorm (z a) ^ d := by
  rw [map_pow]
  induction d with
  | zero => simp only [pow_zero, hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

theorem norm_le_supNorm_pow (z : R →ₐ[k] HahnRing κ) (I : Ideal R) (d : ℕ) :
    ∀ x ∈ I ^ d, hahnNorm (z x) ≤ setNorm z (I : Set R) ^ d := by
  induction d with
  | zero =>
    intro x _
    rw [pow_zero]
    exact hahnNorm_le_one _
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul, hahnNorm_mul, pow_succ]
      exact mul_le_mul (ih a ha) (le_supNorm z hb) (hahnNorm_nonneg _)
        (pow_nonneg (supNorm_nonneg z _) _)
    · intro a b ha hb
      rw [map_add]
      exact (hahnNorm_add_le_max _ _).trans (max_le ha hb)

theorem supNorm_pow (z : R →ₐ[k] HahnRing κ) (I : Ideal R) (d : ℕ) :
    setNorm z ((I ^ d : Ideal R) : Set R) = setNorm z (I : Set R) ^ d := by
  refine le_antisymm (supNorm_le z (pow_nonneg (supNorm_nonneg z _) _)
    (norm_le_supNorm_pow z I d)) ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero, pow_zero]
    have h1 : hahnNorm (z 1) ≤ setNorm z (((I ^ 0 : Ideal R)) : Set R) :=
      le_supNorm z (S := ((I ^ 0 : Ideal R) : Set R)) (a := 1) (by rw [pow_zero, Ideal.one_eq_top]; exact (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)))
    rwa [map_one, hahnNorm_one] at h1
  · set T := setNorm z ((I ^ d : Ideal R) : Set R) with hT
    have hT0 : 0 ≤ T := supNorm_nonneg z _
    have hd0 : d ≠ 0 := hd.ne'
    set t : ℝ := T ^ ((d : ℝ)⁻¹) with ht
    have ht0 : 0 ≤ t := Real.rpow_nonneg hT0 _
    have htd : t ^ d = T := Real.rpow_inv_natCast_pow hT0 hd0
    suffices hs : setNorm z (I : Set R) ≤ t by
      calc setNorm z (I : Set R) ^ d ≤ t ^ d := pow_le_pow_left₀ (supNorm_nonneg z _) hs d
        _ = T := htd
    refine supNorm_le z ht0 fun a ha => ?_
    by_contra hlt
    rw [not_le] at hlt
    have h1 : hahnNorm (z a) ^ d ≤ T := by
      rw [← norm_eval_pow]
      exact le_supNorm z (Ideal.pow_mem_pow ha d)
    have h2 : t ^ d < hahnNorm (z a) ^ d := pow_lt_pow_left₀ hlt ht0 hd0
    linarith

private theorem hahnNorm_pow_aux (w : HahnRing κ) (d : ℕ) : hahnNorm (w ^ d) = hahnNorm w ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

private theorem hahnNorm_sum_le_aux {ι : Type*} (s : Finset ι) (f : ι → HahnRing κ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, hahnNorm (f i) ≤ B) : hahnNorm (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, hahnNorm_zero]; exact hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hahnNorm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem supNorm_integralClosure (z : R →ₐ[k] HahnRing κ) (I : Ideal R) :
    setNorm z (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal I : Set R) = setNorm z (I : Set R) := by
  refine le_antisymm ?_ (supNorm_mono z
    (Desingularization.FunctorialResolution.IntegralClosurePowers.le_integralClosureIdeal I))
  refine supNorm_le z (supNorm_nonneg z _) fun x hx => ?_
  rw [SetLike.mem_coe,
    Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureIdeal_iff,
    Desingularization.FunctorialResolution.IntegralClosurePowers.IsIntegralOverIdeal.eq_1] at hx
  obtain ⟨n, c, hc, heq⟩ := hx
  set s := setNorm z (I : Set R) with hs
  set y := hahnNorm (z x) with hy
  have hs0 : 0 ≤ s := supNorm_nonneg z _
  by_contra hlt
  rw [not_le] at hlt
  have hy0 : 0 < y := hs0.trans_lt hlt
  have heq' : z x ^ n = -∑ i ∈ Finset.range n, z (c (n - i)) * z x ^ i := by
    have := congrArg z heq
    rw [map_add, map_sum, map_zero, map_pow] at this
    simp only [map_mul, map_pow] at this
    exact eq_neg_of_add_eq_zero_left this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Finset.range_zero, Finset.sum_empty, neg_zero] at heq'
    have h1 := congrArg hahnNorm heq'
    rw [hahnNorm_one, hahnNorm_zero] at h1
    exact one_ne_zero h1
  · have hterm : ∀ i ∈ Finset.range n,
        hahnNorm (z (c (n - i)) * z x ^ i) ≤ s * y ^ (n - 1) := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      rw [hahnNorm_mul, hahnNorm_pow_aux]
      have hci : hahnNorm (z (c (n - i))) ≤ s ^ (n - i) := norm_le_supNorm_pow z I (n - i) _ (hc _)
      have hni : n - i = (n - 1 - i) + 1 := by omega
      calc hahnNorm (z (c (n - i))) * y ^ i ≤ s ^ (n - i) * y ^ i :=
            mul_le_mul_of_nonneg_right hci (pow_nonneg hy0.le _)
        _ = s * (s ^ (n - 1 - i) * y ^ i) := by rw [hni, pow_succ]; ring
        _ ≤ s * (y ^ (n - 1 - i) * y ^ i) := by
            gcongr
        _ = s * y ^ (n - 1) := by rw [← pow_add]; congr 2; omega
    have hsum := hahnNorm_sum_le_aux (Finset.range n) _ (mul_nonneg hs0 (pow_nonneg hy0.le _)) hterm
    rw [← hahnNorm_neg, ← heq', hahnNorm_pow_aux] at hsum
    have hn' : n = (n - 1) + 1 := by omega
    rw [hn', pow_succ] at hsum
    rw [← hn'] at hsum
    have hpos : 0 < y ^ (n - 1) := pow_pos hy0 _
    nlinarith

theorem supNorm_map {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') (z : R' →ₐ[k] HahnRing κ) (I : Ideal R) :
    setNorm z ((I.map φ : Ideal R') : Set R') = setNorm (z.comp φ) (I : Set R) := by
  refine le_antisymm ?_ ?_
  · change setNorm z ((Ideal.span (φ '' (I : Set R)) : Ideal R') : Set R') ≤ _
    rw [supNorm_span]
    refine supNorm_le z (supNorm_nonneg _ _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact le_supNorm (z.comp φ) ha
  · refine supNorm_le _ (supNorm_nonneg _ _) fun a ha => ?_
    exact le_supNorm z (Ideal.mem_map_of_mem φ ha)

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
