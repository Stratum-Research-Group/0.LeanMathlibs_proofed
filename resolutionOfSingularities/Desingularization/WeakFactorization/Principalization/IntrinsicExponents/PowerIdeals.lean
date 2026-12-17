import Mathlib
namespace Desingularization.WeakFactorization.Principalization.IntrinsicExponents
open Finset

section
variable {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι] (z : ι → A)

def powerIdeal (T : Finset ι) (b : ι → ℕ) : Ideal A := Ideal.span ((fun i => z i ^ b i) '' (T : Set ι))

theorem pow_mem_powerIdeal {T : Finset ι} {i : ι} (h : i ∈ T) (b : ι → ℕ) : z i ^ b i ∈ powerIdeal z T b := by
  exact Ideal.subset_span ⟨i, Finset.mem_coe.2 h, rfl⟩

theorem powerIdeal_erase {T : Finset ι} {i0 : ι} (h : i0 ∈ T) (b : ι → ℕ) :
    powerIdeal z T b = powerIdeal z (T.erase i0) b ⊔ Ideal.span {z i0 ^ b i0} := by
  unfold powerIdeal
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]

theorem powerIdeal_congr {T : Finset ι} {b b' : ι → ℕ} (h : ∀ i ∈ T, b i = b' i) : powerIdeal z T b = powerIdeal z T b' := by
  unfold powerIdeal
  congr 1
  apply Set.image_congr
  intro i hi
  simp only [h i (Finset.mem_coe.1 hi)]

theorem powerIdeal_anti {T : Finset ι} {b b' : ι → ℕ} (h : ∀ i ∈ T, b' i ≤ b i) : powerIdeal z T b ≤ powerIdeal z T b' := by
  unfold powerIdeal
  rw [Ideal.span_le]
  rintro _ ⟨i, hi, rfl⟩
  have hiT : i ∈ T := Finset.mem_coe.1 hi
  show z i ^ b i ∈ _
  rw [← pow_mul_pow_sub (z i) (h i hiT)]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

theorem powerIdeal_of_eq_one {T : Finset ι} {b : ι → ℕ} (h : ∀ i ∈ T, b i = 1) :
    powerIdeal z T b = Ideal.span (z '' (T : Set ι)) := by
  unfold powerIdeal
  congr 1
  apply Set.image_congr
  intro i hi
  simp only [h i (Finset.mem_coe.1 hi), pow_one]

theorem sum_update_of_mem {T : Finset ι} {i0 : ι} (h : i0 ∈ T) (b : ι → ℕ) (v : ℕ) :
    ∑ i ∈ T, Function.update b i0 v i = v + ∑ i ∈ T.erase i0, b i := by
  rw [← Finset.add_sum_erase T _ h, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem powerIdeal_update {T : Finset ι} {i0 : ι} (h : i0 ∈ T) (b : ι → ℕ) (v : ℕ) :
    powerIdeal z T (Function.update b i0 v) = powerIdeal z (T.erase i0) b ⊔ Ideal.span {z i0 ^ v} := by
  rw [powerIdeal_erase z h, Function.update_self]
  congr 1
  apply powerIdeal_congr
  intro i hi
  exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _

theorem exists_eq_add_mul_of_mem_sup_span {I : Ideal A} {x f : A} (h : f ∈ I ⊔ Ideal.span {x}) : ∃ q ∈ I, ∃ s : A, f = q + s * x := by
  obtain ⟨q, hq, w, hw, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  exact ⟨q, hq, s, rfl⟩

theorem add_mul_mem_sup_span {I : Ideal A} {x q s : A} (hq : q ∈ I) : q + s * x ∈ I ⊔ Ideal.span {x} := by
  exact Ideal.add_mem _ (Ideal.mem_sup_left hq) (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨s, rfl⟩))

end

section
variable {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι] {z : ι → A}
  (hP : ∀ U : Finset ι, (Ideal.span (z '' (U : Set ι))).IsPrime)
  (hN : ∀ (U : Finset ι) (j : ι), j ∉ U → z j ∉ Ideal.span (z '' (U : Set ι)))
include hP hN

theorem mem_powerIdeal_of_mul_mem_of_sum_le (n : ℕ) : ∀ (T : Finset ι) (b : ι → ℕ), ∑ i ∈ T, b i ≤ n → ∀ j, j ∉ T → ∀ f : A,
    z j * f ∈ powerIdeal z T b → f ∈ powerIdeal z T b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T b hsum j hj f hf
  by_cases h0 : ∃ i ∈ T, b i = 0
  · obtain ⟨i, hi, hbi⟩ := h0
    have h1 : (1 : A) ∈ powerIdeal z T b := by
      have := pow_mem_powerIdeal z hi b
      rwa [hbi, pow_zero] at this
    rw [(Ideal.eq_top_iff_one _).2 h1]
    exact Submodule.mem_top
  by_cases h2 : ∃ i ∈ T, 2 ≤ b i
  · obtain ⟨i0, hi0, hk⟩ := h2
    have hsplit := Finset.add_sum_erase T b hi0
    have hs1 := sum_update_of_mem hi0 b (b i0 - 1)
    have hs2 := sum_update_of_mem hi0 b 1
    have hregI : ∀ g : A, z i0 * g ∈ powerIdeal z (T.erase i0) b → g ∈ powerIdeal z (T.erase i0) b :=
      ih (n - b i0) (by omega) (T.erase i0) b (by omega) i0 (by simp)
    have hreg : ∀ m : ℕ, ∀ g : A, z i0 ^ m * g ∈ powerIdeal z (T.erase i0) b →
        g ∈ powerIdeal z (T.erase i0) b := by
      intro m
      induction m with
      | zero => intro g hg; simpa using hg
      | succ m ihm =>
        intro g hg
        apply ihm
        apply hregI
        rw [pow_succ', mul_assoc] at hg
        exact hg
    have hT : powerIdeal z T b = powerIdeal z (T.erase i0) b ⊔ Ideal.span {z i0 ^ b i0} :=
      powerIdeal_erase z hi0 b
    have hT1 : powerIdeal z T (Function.update b i0 (b i0 - 1)) =
        powerIdeal z (T.erase i0) b ⊔ Ideal.span {z i0 ^ (b i0 - 1)} := powerIdeal_update z hi0 b _
    have hT2 : powerIdeal z T (Function.update b i0 1) =
        powerIdeal z (T.erase i0) b ⊔ Ideal.span {z i0} := by
      rw [powerIdeal_update z hi0 b, pow_one]
    have e : z i0 ^ b i0 = z i0 ^ (b i0 - 1) * z i0 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hT] at hf ⊢
    have hle : Ideal.span {z i0 ^ b i0} ≤ Ideal.span {z i0 ^ (b i0 - 1)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow _ (Nat.sub_le _ _)
    have hf' : z j * f ∈ powerIdeal z T (Function.update b i0 (b i0 - 1)) := by
      rw [hT1]
      exact (sup_le_sup_left hle _) hf
    have hf1 := ih (n - 1) (by omega) T _ (by omega) j hj f hf'
    rw [hT1] at hf1
    obtain ⟨q, hq, s, rfl⟩ := exists_eq_add_mul_of_mem_sup_span hf1
    have hzq : z j * q ∈ powerIdeal z (T.erase i0) b := Ideal.mul_mem_left _ _ hq
    have h3 : z j * s * z i0 ^ (b i0 - 1) ∈ powerIdeal z (T.erase i0) b ⊔ Ideal.span {z i0 ^ b i0} := by
      have : z j * s * z i0 ^ (b i0 - 1) = z j * (q + s * z i0 ^ (b i0 - 1)) - z j * q := by ring
      rw [this]
      exact Ideal.sub_mem _ hf (Ideal.mem_sup_left hzq)
    obtain ⟨q2, hq2, t, ht⟩ := exists_eq_add_mul_of_mem_sup_span h3
    have h4 : z i0 ^ (b i0 - 1) * (z j * s - t * z i0) ∈ powerIdeal z (T.erase i0) b := by
      have : z i0 ^ (b i0 - 1) * (z j * s - t * z i0) = q2 := by
        linear_combination ht + t * e
      rw [this]
      exact hq2
    have h5 := hreg _ _ h4
    have h6 : z j * s ∈ powerIdeal z T (Function.update b i0 1) := by
      rw [hT2]
      have : z j * s = (z j * s - t * z i0) + t * z i0 := by ring
      rw [this]
      exact add_mul_mem_sup_span h5
    have h7 := ih (n - 1) (by omega) T _ (by omega) j hj s h6
    rw [hT2] at h7
    obtain ⟨q3, hq3, u, rfl⟩ := exists_eq_add_mul_of_mem_sup_span h7
    have : q + (q3 + u * z i0) * z i0 ^ (b i0 - 1) =
        (q + q3 * z i0 ^ (b i0 - 1)) + u * z i0 ^ b i0 := by
      rw [e]; ring
    rw [this]
    exact add_mul_mem_sup_span (Ideal.add_mem _ hq (Ideal.mul_mem_right _ _ hq3))
  push_neg at h0 h2
  have h1 : ∀ i ∈ T, b i = 1 := fun i hi => by
    have := h0 i hi
    have := h2 i hi
    omega
  rw [powerIdeal_of_eq_one z h1] at hf ⊢
  rcases (hP T).mem_or_mem hf with h | h
  · exact absurd h (hN T j hj)
  · exact h

theorem mem_powerIdeal_of_mul_mem {T : Finset ι} (b : ι → ℕ) {j : ι} (hj : j ∉ T) {f : A} (hf : z j * f ∈ powerIdeal z T b) :
    f ∈ powerIdeal z T b := by
  exact mem_powerIdeal_of_mul_mem_of_sum_le hP hN _ T b le_rfl j hj f hf

theorem mem_powerIdeal_of_pow_mul_mem {T : Finset ι} (b : ι → ℕ) {j : ι} (hj : j ∉ T) (m : ℕ) :
    ∀ f : A, z j ^ m * f ∈ powerIdeal z T b → f ∈ powerIdeal z T b := by
  induction m with
  | zero => intro f hf; simpa using hf
  | succ m ih =>
    intro f hf
    apply ih
    apply mem_powerIdeal_of_mul_mem hP hN b hj
    rw [pow_succ', mul_assoc] at hf
    exact hf

theorem prod_pow_notMem_powerIdeal_of_sum_le (n : ℕ) : ∀ (T : Finset ι) (c : ι → ℕ), ∑ i ∈ T, c i ≤ n →
    ∏ i ∈ T, z i ^ c i ∉ powerIdeal z T (fun i => c i + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T c hc
  by_cases h0 : ∀ i ∈ T, c i = 0
  · have hprod : ∏ i ∈ T, z i ^ c i = 1 :=
      Finset.prod_eq_one (fun i hi => by rw [h0 i hi, pow_zero])
    rw [hprod, powerIdeal_of_eq_one z (fun i hi => by simp [h0 i hi])]
    intro h1
    exact (hP T).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  push_neg at h0
  obtain ⟨i0, hi0, hc0⟩ := h0
  intro hmem
  have hsplit := Finset.add_sum_erase T c hi0
  have hs' := sum_update_of_mem hi0 c (c i0 - 1)
  apply ih (n - 1) (by omega) T (Function.update c i0 (c i0 - 1)) (by omega)
  have hE : powerIdeal z T (fun i => c i + 1) =
      powerIdeal z (T.erase i0) (fun i => c i + 1) ⊔ Ideal.span {z i0 ^ (c i0 + 1)} :=
    powerIdeal_erase z hi0 _
  have hE' : powerIdeal z T (fun i => Function.update c i0 (c i0 - 1) i + 1) =
      powerIdeal z (T.erase i0) (fun i => c i + 1) ⊔ Ideal.span {z i0 ^ c i0} := by
    rw [powerIdeal_erase z hi0]
    have hu : Function.update c i0 (c i0 - 1) i0 + 1 = c i0 := by
      rw [Function.update_self]; omega
    congr 1
    · apply powerIdeal_congr
      intro i hi
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · show Ideal.span {z i0 ^ (Function.update c i0 (c i0 - 1) i0 + 1)} = _
      rw [hu]
  have hR : ∏ i ∈ T, z i ^ Function.update c i0 (c i0 - 1) i =
      z i0 ^ (c i0 - 1) * ∏ i ∈ T.erase i0, z i ^ c i := by
    rw [← Finset.mul_prod_erase T _ hi0, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hR0 : ∏ i ∈ T, z i ^ c i = z i0 ^ c i0 * ∏ i ∈ T.erase i0, z i ^ c i :=
    (Finset.mul_prod_erase T _ hi0).symm
  rw [hR0, hE] at hmem
  rw [hR, hE']
  obtain ⟨q, hq, s, hqs⟩ := exists_eq_add_mul_of_mem_sup_span hmem
  have hx1 : z i0 ^ c i0 = z i0 * z i0 ^ (c i0 - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hx2 : z i0 ^ (c i0 + 1) = z i0 * z i0 ^ c i0 := pow_succ' _ _
  have hg : z i0 * (z i0 ^ (c i0 - 1) * ∏ i ∈ T.erase i0, z i ^ c i - s * z i0 ^ c i0) ∈
      powerIdeal z (T.erase i0) (fun i => c i + 1) := by
    have : z i0 * (z i0 ^ (c i0 - 1) * ∏ i ∈ T.erase i0, z i ^ c i - s * z i0 ^ c i0) = q := by
      linear_combination hqs - (∏ i ∈ T.erase i0, z i ^ c i) * hx1 + s * hx2
    rw [this]
    exact hq
  have hg' := mem_powerIdeal_of_mul_mem hP hN (fun i => c i + 1) (by simp : i0 ∉ T.erase i0) hg
  have := add_mul_mem_sup_span (x := z i0 ^ c i0) (s := s) hg'
  rwa [sub_add_cancel] at this

theorem prod_pow_notMem_powerIdeal (T : Finset ι) (c : ι → ℕ) : ∏ i ∈ T, z i ^ c i ∉ powerIdeal z T (fun i => c i + 1) := by
  exact prod_pow_notMem_powerIdeal_of_sum_le hP hN _ T c le_rfl

theorem exists_exponent_le_of_mem_span [Fintype ι] (Y : Finset ι) (S : Set (ι → ℕ)) (c : ι → ℕ) (hcY : ∀ i ∈ Y, c i = 0)
    (h : ∏ i, z i ^ c i ∈ Ideal.span ((fun b => ∏ i, z i ^ b i) '' S) ⊔ Ideal.span (z '' (Y : Set ι))) :
    ∃ b ∈ S, ∀ i, i ∉ Y → b i ≤ c i := by
  by_contra hcon
  push_neg at hcon
  apply prod_pow_notMem_powerIdeal hP hN Finset.univ c
  have hle : Ideal.span ((fun b => ∏ i, z i ^ b i) '' S) ⊔ Ideal.span (z '' (Y : Set ι)) ≤
      powerIdeal z Finset.univ (fun i => c i + 1) := by
    apply sup_le
    · rw [Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨i, hiY, hlt⟩ := hcon b hb
      show ∏ j, z j ^ b j ∈ _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      apply Ideal.mul_mem_right
      rw [← pow_mul_pow_sub (z i) (hlt : c i + 1 ≤ b i)]
      exact Ideal.mul_mem_right _ _ (pow_mem_powerIdeal z (Finset.mem_univ i) (fun i => c i + 1))
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have := pow_mem_powerIdeal z (Finset.mem_univ i) (fun i => c i + 1)
      simpa [hcY i (Finset.mem_coe.1 hi)] using this
  exact hle h
end

end Desingularization.WeakFactorization.Principalization.IntrinsicExponents
