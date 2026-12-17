import Mathlib
import Foliation.Curves.GlobalStep.DescentMovesStatements

namespace Foliation.Curves.GlobalStep

universe u

theorem leibniz_map_adjoin_le {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (φ : L → L) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = x * φ y + y * φ x)
    (s : Set L) (T : Subalgebra k L) (hsT : Algebra.adjoin k s ≤ T)
    (halg : ∀ c : k, φ (algebraMap k L c) ∈ T) (hs : ∀ x ∈ s, φ x ∈ T) :
    ∀ x ∈ Algebra.adjoin k s, φ x ∈ T := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hs x h
  | algebraMap c => exact halg c
  | add x y _ _ ihx ihy => rw [hadd]; exact T.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [hmul]; exact T.add_mem (T.mul_mem (hsT hx) ihy) (T.mul_mem (hsT hy) ihx)

theorem rootScaledDerivationIteratePowMem : RootScaledDerivationIteratePowMem := by
  intro k L _ _ _ _ K' D hD g m hg hm hgm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set u := D g / g with hu
  have hDg : D g = g * u := by rw [hu]; field_simp
  have hDpow : ∀ n : ℕ, D (g ^ n) = (n : L) * g ^ n * u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, hDg, smul_eq_mul, smul_eq_mul]; push_cast; ring
  have huK : u ∈ K' := by
    have hmL : (m : L) ≠ 0 := by exact_mod_cast hm.ne'
    have hgm0 : g ^ m ≠ 0 := pow_ne_zero _ hg
    have : u = D (g ^ m) / ((m : L) * g ^ m) := by rw [hDpow]; field_simp
    rw [this]
    exact K'.div_mem (hD _ hgm) (K'.mul_mem (natCast_mem K' m) hgm)
  intro j
  induction j with
  | zero => intro f hf; simpa using hf
  | succ j ih =>
    intro f hf
    rw [Function.iterate_succ_apply']
    have hh := ih f hf
    set y := (⇑(g⁻¹ • D))^[j] f
    have key : g ^ (j + 1) * (g⁻¹ • D) y = D (g ^ j * y) - (j : L) * (g ^ j * y) * u := by
      rw [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, hDpow, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [key]
    exact K'.sub_mem (hD _ hh) (K'.mul_mem (K'.mul_mem (natCast_mem K' j) hh) huK)

theorem derivation_iterate_mem {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] (A : Subalgebra k L)
    (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) (j : ℕ) {x : L} (hx : x ∈ A) :
    (⇑θ)^[j] x ∈ A := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact hA _ ih

section descent

variable {k L : Type u} [Field k] [Field L] [Algebra k L] (A : Subalgebra k L) (θ : Derivation k L L)
  (hA : ∀ a ∈ A, θ a ∈ A) {r : ℕ} (f : Fin r → L) (hf : ∀ i, f i ∈ A)

include hA hf in
theorem derivation_mem_iteratedDerivationIdeal_succ (n : ℕ) (y : A) (hy : y ∈ iteratedDerivationIdeal A θ f n) :
    (⟨θ y, hA _ y.2⟩ : A) ∈ iteratedDerivationIdeal A θ f (n + 1) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, i, hxi⟩ := hx
    apply Submodule.subset_span
    refine ⟨j + 1, by omega, i, ?_⟩
    simp only [hxi, Function.iterate_succ_apply']
  | zero =>
    rw [show (⟨θ ((0 : A) : L), hA _ (0 : A).2⟩ : A) = 0 from by ext; simp]
    exact Ideal.zero_mem _
  | add x y _ _ ihx ihy =>
    have : (⟨θ ((x + y : A) : L), hA _ (x + y).2⟩ : A) = ⟨θ x, hA _ x.2⟩ + ⟨θ y, hA _ y.2⟩ := by
      ext; simp
    rw [this]; exact Ideal.add_mem _ ihx ihy
  | smul c x hx ihx =>
    have hmono : iteratedDerivationIdeal A θ f n ≤ iteratedDerivationIdeal A θ f (n + 1) := by
      apply Ideal.span_mono
      rintro z ⟨j, hj, i, hz⟩; exact ⟨j, by omega, i, hz⟩
    have : (⟨θ ((c • x : A) : L), hA _ (c • x).2⟩ : A) =
        c * ⟨θ x, hA _ x.2⟩ + (⟨θ c, hA _ c.2⟩ : A) * x := by
      ext; simp [Derivation.leibniz, smul_eq_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihx) (Ideal.mul_mem_left _ _ (hmono hx))

theorem iteratedDerivationIdeal_mono (n : ℕ) : iteratedDerivationIdeal A θ f n ≤ iteratedDerivationIdeal A θ f (n + 1) := by
  apply Ideal.span_mono
  rintro z ⟨j, hj, i, hz⟩; exact ⟨j, by omega, i, hz⟩

end descent

theorem derivationIdealChain_stabilises : IteratedDerivationIdealChainStabilizes := by
  intro k L _ _ _ _ A θ hA r f hf
  refine ⟨?_, ?_, ?_⟩
  · unfold iteratedDerivationIdeal
    congr 1
    ext x
    simp
  · intro n
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro x ⟨j, hj, i, hx⟩
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, by omega, i, hx⟩)
      · have hjn : j = n + 1 := by omega
        subst hjn
        apply Ideal.mem_sup_right
        apply Ideal.subset_span
        refine ⟨⟨(⇑θ)^[n] (f i), derivation_iterate_mem A θ hA n (hf i)⟩, Ideal.subset_span ⟨n, le_rfl, i, rfl⟩, ?_⟩
        rw [hx, Function.iterate_succ_apply']
    · apply sup_le (iteratedDerivationIdeal_mono A θ f n)
      apply Ideal.span_le.mpr
      rintro x ⟨y, hy, hx⟩
      have := derivation_mem_iteratedDerivationIdeal_succ A θ hA f hf n y hy
      have hxe : x = ⟨θ y, hA _ y.2⟩ := Subtype.ext hx
      rw [hxe]; exact this
  · intro hN
    have hmon : Monotone (iteratedDerivationIdeal A θ f) := monotone_nat_of_le_succ (iteratedDerivationIdeal_mono A θ f)
    obtain ⟨k₀, hk₀⟩ := (monotone_stabilizes_iff_noetherian (R := A) (M := A)).mpr hN
      ⟨iteratedDerivationIdeal A θ f, hmon⟩
    have hk : ∀ m, k₀ ≤ m → iteratedDerivationIdeal A θ f k₀ = iteratedDerivationIdeal A θ f m := hk₀
    refine ⟨k₀, fun n hn => ⟨(hk n hn).symm, ?_⟩⟩
    intro y hy
    refine ⟨⟨θ y, hA _ y.2⟩, ?_, rfl⟩
    have h1 := derivation_mem_iteratedDerivationIdeal_succ A θ hA f hf k₀ y hy
    rwa [← hk (k₀ + 1) (by omega)] at h1

theorem mul_derivation_pow {k L : Type*} [CommRing k] [Field L] [Algebra k L] (θ : Derivation k L L)
    (t : L) (j : ℕ) : t * θ (t ^ j) = (j : L) * t ^ j * θ t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc t t, mul_comm t t,
      mul_assoc t t, ih]
    push_cast; ring

theorem smallestIdealStableUnderScaledDerivation : SmallestIdealStableUnderScaledDerivation := by
  intro k L _ _ _ _ A θ hA t ht hθt r f hf b
  have gmem : ∀ (j : ℕ) (i : Fin r), t ^ j * (⇑θ)^[j] (f i) ∈ A := fun j i =>
    A.mul_mem (A.pow_mem ht j) (derivation_iterate_mem A θ hA j (hf i))
  have gen : ∀ (j : ℕ) (i : Fin r), (⟨_, gmem j i⟩ : A) ∈ b := fun j i =>
    Ideal.subset_span ⟨j, i, rfl⟩
  have tmem : ∀ y : A, t * θ (y : L) ∈ A := fun y => A.mul_mem ht (hA _ y.2)
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx
    exact Ideal.subset_span ⟨0, i, by simp [hx]⟩
  · intro y hy
    refine ⟨⟨_, tmem y⟩, ?_, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, i, hxi⟩ := hx
      have : (⟨t * θ (x : L), tmem x⟩ : A) = ⟨_, gmem (j + 1) i⟩ +
          (⟨(j : L) * θ t, A.mul_mem (natCast_mem A j) hθt⟩ : A) * x := by
        ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, hxi, Derivation.leibniz, smul_eq_mul,
          Function.iterate_succ_apply']
        have h2 := mul_derivation_pow θ t j
        linear_combination ((⇑θ)^[j] (f i)) * h2
      rw [this]
      exact Ideal.add_mem _ (gen _ _) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, i, hxi⟩))
    | zero =>
      rw [show (⟨t * θ ((0 : A) : L), tmem 0⟩ : A) = 0 from by ext; simp]
      exact Ideal.zero_mem _
    | add x y _ _ ihx ihy =>
      have : (⟨t * θ ((x + y : A) : L), tmem (x + y)⟩ : A) = ⟨_, tmem x⟩ + ⟨_, tmem y⟩ := by
        ext; simp [mul_add]
      rw [this]; exact Ideal.add_mem _ ihx ihy
    | smul c x hx ihx =>
      have : (⟨t * θ ((c • x : A) : L), tmem (c • x)⟩ : A) = c * ⟨_, tmem x⟩ + ⟨_, tmem c⟩ * x := by
        ext; simp [Derivation.leibniz, smul_eq_mul]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihx) (Ideal.mul_mem_left _ _ hx)
  · intro c hfc hc
    apply Ideal.span_le.mpr
    rintro x ⟨j, i, hx⟩
    have hx' : x = ⟨_, gmem j i⟩ := Subtype.ext hx
    rw [hx']
    clear hx hx' x
    induction j with
    | zero => exact hfc i _ (by simp)
    | succ j ih =>
      obtain ⟨z, hz, hzv⟩ := hc _ ih
      have : (⟨_, gmem (j + 1) i⟩ : A) = z -
          (⟨(j : L) * θ t, A.mul_mem (natCast_mem A j) hθt⟩ : A) * ⟨_, gmem j i⟩ := by
        ext
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hzv, Derivation.leibniz, smul_eq_mul,
          Function.iterate_succ_apply']
        have h2 := mul_derivation_pow θ t j
        linear_combination (-((⇑θ)^[j] (f i))) * h2
      rw [this]
      exact Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ ih)

end Foliation.Curves.GlobalStep
