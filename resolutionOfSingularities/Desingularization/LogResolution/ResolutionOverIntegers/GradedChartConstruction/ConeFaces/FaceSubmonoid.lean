import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

namespace FaceMonomials

section
variable {K : Type u} [Field K]

theorem unitMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a = ∏ i, ((e i : K)) ^ (a i) := by
  simp [unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial_eq_prod, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (Units.ne_zero _) _ _

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  rw [unitMonomial_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem unitMonomial_natCast {r : ℕ} (e : Fin r → Kˣ) (n : Fin r → ℕ) :
    unitMonomial e (fun i => (n i : ℤ)) = ∏ i, (e i : K) ^ n i := by
  rw [unitMonomial_eq_prod]
  exact Finset.prod_congr rfl fun i _ => zpow_natCast _ _

theorem laurentMonomial_zero {K' : Type u} [Field K'] {l : ℕ} (v : Fin l → K') : laurentMonomial v 0 = 1 := by
  simp [laurentMonomial]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem prod_pow_mem (A : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ A) (n : Fin r → ℕ) :
    ∏ i, (e i : K) ^ n i ∈ A :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (he i) _

theorem prod_pow_not_mem_of_not_memIdeal (A : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ A) (n : Fin r → ℕ)
    (𝔭 : Ideal A) (h𝔭 : 𝔭.IsPrime) (hn : ∀ i, n i ≠ 0 → ¬ MemIdeal 𝔭 (e i : K)) :
    (⟨_, prod_pow_mem A e he n⟩ : A) ∉ 𝔭 := by
  have heq : (⟨_, prod_pow_mem A e he n⟩ : A) = ∏ i, (⟨e i, he i⟩ : A) ^ n i := by
    apply Subtype.ext
    simp
  rw [heq]
  intro hmem
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := h𝔭)).1 hmem
  by_cases h0 : n i = 0
  · rw [h0, pow_zero] at hi
    exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 hi)
  · exact hn i h0 ⟨he i, h𝔭.mem_of_pow_mem _ hi⟩

theorem exists_eq_neg_of_mem_closure_neg_single {r l : ℕ} (U : Set (Fin r)) (z : (Fin r → ℤ) × (Fin l → ℤ))
    (hz : z ∈ AddSubmonoid.closure {q | ∃ i ∈ U, q = (-(Pi.single i 1 : Fin r → ℤ), (0 : Fin l → ℤ))}) :
    ∃ n : Fin r → ℕ, (∀ i, n i ≠ 0 → i ∈ U) ∧ z = (-(fun i => (n i : ℤ)), 0) := by
  classical
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · by_cases h : j = i
      · subst h
        exact hi
      · simp [h] at hj
    · refine Prod.ext ?_ rfl
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [Pi.single_apply, h]
  | zero => exact ⟨0, by simp, by ext <;> simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    refine ⟨n + m, fun i hi => ?_, ?_⟩
    · by_cases h : n i = 0
      · exact hm i (by simpa [h] using hi)
      · exact hn i h
    · refine Prod.ext ?_ (by simp)
      funext j
      simp only [Prod.fst_add, Pi.add_apply, Pi.neg_apply, Nat.cast_add]
      ring
end

end FaceMonomials

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.FaceMonomials in
theorem negBasisNotMemFaceSubmonoid (k : Type u) [CommRing k] : NegBasisNotMemFaceSubmonoid k := by
  intro K K' _ _ _ _ _ _ A r l e v M0 he _hM0 P _hP 𝔭 h𝔭 hU j hj hmem
  classical
  obtain ⟨hjA, hj𝔭⟩ := hj
  obtain ⟨y, hy, z, hz, hyz⟩ := AddSubmonoid.mem_sup.1 hmem
  obtain ⟨n, hn, rfl⟩ := exists_eq_neg_of_mem_closure_neg_single _ z hz
  set w : Fin r → ℤ := fun i => (n i : ℤ) with hw
  have hy' : y = (w - Pi.single j 1, 0) := by
    rw [eq_sub_of_add_eq hyz]
    refine Prod.ext ?_ (by simp)
    funext i
    simp [sub_eq_add_neg, add_comm]
  have hyS : y ∈ saturation M0 := ⟨1, one_pos, by simpa using hy⟩
  have hχ : algebraMap K K' (unitMonomial e y.1) * laurentMonomial v y.2 ∈ monomialSubalgebra A e v (saturation M0) :=
    Algebra.subset_adjoin (Or.inr ⟨y, hyS, rfl⟩)
  obtain ⟨h1, hP1⟩ := (hU ⟨e j, hjA⟩).1 hj𝔭
  have hP2 : (⟨_, h1⟩ : monomialSubalgebra A e v (saturation M0)) * ⟨_, hχ⟩ ∈ P := P.mul_mem_right _ hP1
  have hkey : algebraMap K K' ((⟨_, prod_pow_mem A e he n⟩ : A) : K)
      = algebraMap K K' ((⟨e j, hjA⟩ : A) : K) * (algebraMap K K' (unitMonomial e y.1) * laurentMonomial v y.2) := by
    have h2 : unitMonomial e w = (e j : K) * unitMonomial e (w - Pi.single j 1) := by
      rw [← unitMonomial_single e j, ← unitMonomial_add]
      congr 1
      abel
    simp only [hy', laurentMonomial_zero, mul_one]
    rw [← map_mul, ← h2, hw, unitMonomial_natCast]
  have hmemB : algebraMap K K' ((⟨_, prod_pow_mem A e he n⟩ : A) : K) ∈ monomialSubalgebra A e v (saturation M0) :=
    hkey ▸ Subalgebra.mul_mem _ h1 hχ
  have hin : (⟨_, prod_pow_mem A e he n⟩ : A) ∈ 𝔭 := by
    refine (hU _).2 ⟨hmemB, ?_⟩
    have heqB : (⟨_, hmemB⟩ : monomialSubalgebra A e v (saturation M0)) = ⟨_, h1⟩ * ⟨_, hχ⟩ := Subtype.ext hkey
    rw [heqB]
    exact hP2
  exact prod_pow_not_mem_of_not_memIdeal A e he n 𝔭 h𝔭 (fun i hi => hn i hi) hin

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.FaceMonomials in
theorem monomialMulLocallyMem (k : Type u) [CommRing k] : MonomialMulLocallyMem k := by
  intro K K' _ _ _ _ _ _ A r l e v M0 he 𝔭 h𝔭 a z b hz hab x hx
  classical
  obtain ⟨a₁, s₁, hs₁, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff h𝔭).1 hx
  set zp : Fin r → ℕ := fun i => (z i).toNat with hzp
  set zm : Fin r → ℕ := fun i => (-z i).toNat with hzm
  have hzpm : z = (fun i => (zp i : ℤ)) - (fun i => (zm i : ℤ)) := by
    funext i
    simp only [hzp, hzm, Pi.sub_apply]
    omega
  have hEm : (⟨_, prod_pow_mem A e he zm⟩ : A) ∉ 𝔭 := by
    refine prod_pow_not_mem_of_not_memIdeal A e he zm 𝔭 h𝔭 fun i hi => hz i ?_
    simp only [hzm] at hi
    omega
  refine ⟨s₁ * ⟨_, prod_pow_mem A e he zm⟩, fun h => (h𝔭.mem_or_mem h).elim hs₁ hEm, ?_⟩
  have hs0 : (s₁ : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_ne_zero_of_notMem hs₁
  have hA : (a₁ : K) * ∏ i, (e i : K) ^ zp i ∈ A := Subalgebra.mul_mem _ a₁.2 (prod_pow_mem A e he zp)
  have hkey : (((s₁ * ⟨_, prod_pow_mem A e he zm⟩ : A) : K) * ((a₁ : K) / s₁) * unitMonomial e a)
      = ((a₁ : K) * ∏ i, (e i : K) ^ zp i) * unitMonomial e (a - z) := by
    have h3 : unitMonomial e (fun i => (zm i : ℤ)) * unitMonomial e a
        = unitMonomial e (fun i => (zp i : ℤ)) * unitMonomial e (a - z) := by
      rw [← unitMonomial_add, ← unitMonomial_add]
      congr 1
      rw [hzpm]
      abel
    rw [unitMonomial_natCast, unitMonomial_natCast] at h3
    simp only [Subalgebra.coe_mul]
    field_simp
    linear_combination (a₁ : K) * h3
  rw [hkey, map_mul, mul_assoc]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ?_))
    (Algebra.subset_adjoin (Or.inr ⟨(a - z, b), hab, rfl⟩))
  exact Subalgebra.mem_map.2 ⟨_, hA, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
