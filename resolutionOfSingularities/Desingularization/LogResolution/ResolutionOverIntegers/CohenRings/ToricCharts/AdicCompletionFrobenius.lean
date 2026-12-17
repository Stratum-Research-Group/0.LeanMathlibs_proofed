import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace CompletionRelativelyPerfect

theorem pow_mem_map_frobenius_comp {p : ℕ} [Fact p.Prime] {B B' : Type*} [CommRing B] [CommRing B'] [CharP B' p]
    (f : B →+* B') (K : Ideal B) {y : B'} (hy : y ∈ K.map f) :
    y ^ p ∈ K.map ((frobenius B' p).comp f) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine Submodule.span_induction (p := fun y _ => y ^ p ∈ K.map ((frobenius B' p).comp f)) ?_ ?_ ?_ ?_
    (show y ∈ Submodule.span B' (f '' (K : Set B)) from hy)
  · rintro _ ⟨k, hk, rfl⟩
    have := Ideal.mem_map_of_mem ((frobenius B' p).comp f) hk
    simpa [frobenius_def] using this
  · simp [zero_pow hp]
  · intro x y _ _ hx hy
    rw [add_pow_char]
    exact add_mem hx hy
  · intro a x _ hx
    rw [smul_eq_mul, mul_pow]
    exact Ideal.mul_mem_left _ _ hx

theorem exists_pow_le_map_frobenius {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [IsNoetherianRing B]
    (J : Ideal B) (n : ℕ) : ∃ N, n ≤ N ∧ J ^ N ≤ (J ^ n).map (frobenius B p) := by
  have hrad : J ^ n ≤ ((J ^ n).map (frobenius B p)).radical := fun x hx =>
    ⟨p, by
      have := Ideal.mem_map_of_mem (frobenius B p) hx
      simpa [frobenius_def] using this⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨n * (k + 1), Nat.le_mul_of_pos_right n (Nat.succ_pos k), ?_⟩
  rw [pow_mul]
  exact le_trans (Ideal.pow_le_pow_right (Nat.le_succ k)) hk

theorem map_frobenius_le {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] (K : Ideal B) :
    K.map (frobenius B p) ≤ K :=
  Ideal.map_le_iff_le_comap.2 fun x hx => by
    show frobenius B p x ∈ K
    rw [frobenius_def]
    exact Ideal.pow_mem_of_mem _ hx p (Fact.out : p.Prime).pos

theorem mem_of_map_mem_of_pow_le {B B' : Type*} [CommRing B] [CommRing B'] (f : B →+* B') (J : Ideal B)
    (hsurj : ∀ (n : ℕ) (b' : B'), ∃ b : B, b' - f b ∈ J.map f ^ n)
    (hinj : ∀ (n : ℕ) (b : B), f b ∈ J.map f ^ n → b ∈ J ^ n)
    {K : Ideal B} {N : ℕ} (hK : J ^ N ≤ K) {b : B} (hb : f b ∈ K.map f) : b ∈ K := by
  let S : Ideal B' :=
    { carrier := {y | ∃ k ∈ K, y - f k ∈ J.map f ^ N}
      add_mem' := by
        rintro x y ⟨k, hk, hx⟩ ⟨l, hl, hy⟩
        refine ⟨k + l, K.add_mem hk hl, ?_⟩
        have e : x + y - f (k + l) = (x - f k) + (y - f l) := by rw [map_add]; ring
        rw [e]
        exact add_mem hx hy
      zero_mem' := ⟨0, K.zero_mem, by simp⟩
      smul_mem' := by
        rintro c y ⟨k, hk, hy⟩
        obtain ⟨c0, hc0⟩ := hsurj N c
        refine ⟨c0 * k, K.mul_mem_left _ hk, ?_⟩
        have e : c • y - f (c0 * k) = c * (y - f k) + f k * (c - f c0) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hc0) }
  have hKS : K.map f ≤ S := Ideal.map_le_iff_le_comap.2 fun k hk =>
    show ∃ k' ∈ K, f k - f k' ∈ J.map f ^ N from ⟨k, hk, by simp⟩
  obtain ⟨k, hk, hbk⟩ := (show ∃ k ∈ K, f b - f k ∈ J.map f ^ N from hKS hb)
  rw [← map_sub] at hbk
  have h1 : b - k ∈ K := hK (hinj N _ hbk)
  have e : b = (b - k) + k := by ring
  rw [e]
  exact K.add_mem h1 hk

theorem mem_smul_top_self {S : Type*} [CommRing S] (I : Ideal S) (x : S) :
    x ∈ (I • ⊤ : Submodule S S) ↔ x ∈ I := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem isAdicComplete_of_cofinal {S : Type*} [CommRing S] {I1 I2 : Ideal S} (h21 : I2 ≤ I1)
    (h12 : ∀ n, ∃ N, I1 ^ N ≤ I2 ^ n) (hc : IsAdicComplete I1 S) : IsAdicComplete I2 S := by
  have hpow : ∀ n, I2 ^ n ≤ I1 ^ n := Ideal.pow_right_mono h21
  refine { haus' := fun x hx => hc.haus' x fun n => ?_, prec' := fun g hg => ?_ }
  · have := hx n
    rw [SModEq.sub_mem, mem_smul_top_self] at this ⊢
    exact hpow n this
  · obtain ⟨L, hL⟩ := hc.prec' g fun {m n} hmn => by
      have := hg hmn
      rw [SModEq.sub_mem, mem_smul_top_self] at this ⊢
      exact hpow m this
    refine ⟨L, fun n => ?_⟩
    obtain ⟨N, hN⟩ := h12 n
    have h1 := hg (le_max_right N n)
    have h2 := hL (max N n)
    rw [SModEq.sub_mem, mem_smul_top_self] at h1 h2 ⊢
    have h3 : g (max N n) - L ∈ I2 ^ n :=
      hN (Ideal.pow_le_pow_right (le_max_left N n) h2)
    have e : g n - L = (g n - g (max N n)) + (g (max N n) - L) := by ring
    rw [e]
    exact add_mem h1 h3

theorem adicCompletion_map_injective {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (h : ∀ (n : ℕ) (x : M), φ x ∈ (I ^ n • ⊤ : Submodule R N) → x ∈ (I ^ n • ⊤ : Submodule R M)) :
    Function.Injective (AdicCompletion.map I φ) := by
  refine (injective_iff_map_eq_zero (AdicCompletion.map I φ)).2 fun x hx => ?_
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have h0 : (AdicCompletion.map I φ x).val n = 0 := by rw [hx]; rfl
  rw [AdicCompletion.map_val_apply, ← hy, LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero] at h0
  rw [AdicCompletion.val_zero_apply, ← hy, Submodule.Quotient.mk_eq_zero]
  exact h n y h0

theorem adicCompletion_map_surjective {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (h : ∀ y : N, ∃ x : M, y - φ x ∈ (I • ⊤ : Submodule R N)) :
    Function.Surjective (AdicCompletion.map I φ) :=
  AdicCompletion.map_surjective_of_mkQ_comp_surjective (I := I) (f := φ) fun y0 => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y0
    obtain ⟨x, hx⟩ := h y
    refine ⟨x, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq _).2 hx).symm

end CompletionRelativelyPerfect
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
