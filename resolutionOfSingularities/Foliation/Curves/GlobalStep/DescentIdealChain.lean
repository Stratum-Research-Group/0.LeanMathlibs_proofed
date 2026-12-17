import Foliation.Curves.GlobalStep.DerivationPowersAndDescent

namespace Foliation.Curves.GlobalStep

universe u

section
variable {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L]

def supSpanDerivImage (A : Subalgebra k L) (θ : Derivation k L L) (I : Ideal A) : Ideal A :=
  I ⊔ Ideal.span {x : A | ∃ y ∈ I, (x : L) = θ (y : L)}

theorem iteratedDerivationIdeal_zero_eq_span_range (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {r : ℕ} (f : Fin r → L)
    (hf : ∀ i, f i ∈ A) : iteratedDerivationIdeal A θ f 0 = Ideal.span {x : A | ∃ i, (x : L) = f i} :=
  (derivationIdealChain_stabilises k L A θ hA r f hf).1

theorem iteratedDerivationIdeal_succ_eq_supSpanDerivImage (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {r : ℕ} (f : Fin r → L)
    (hf : ∀ i, f i ∈ A) (n : ℕ) : iteratedDerivationIdeal A θ f (n + 1) = supSpanDerivImage A θ (iteratedDerivationIdeal A θ f n) :=
  (derivationIdealChain_stabilises k L A θ hA r f hf).2.1 n

theorem iteratedDerivationIdeal_eq_of_iteratedDerivationIdeal_zero_eq (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {r r' : ℕ}
    (f : Fin r → L) (f' : Fin r' → L) (hf : ∀ i, f i ∈ A) (hf' : ∀ i, f' i ∈ A)
    (h0 : iteratedDerivationIdeal A θ f 0 = iteratedDerivationIdeal A θ f' 0) : ∀ n, iteratedDerivationIdeal A θ f n = iteratedDerivationIdeal A θ f' n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [iteratedDerivationIdeal_succ_eq_supSpanDerivImage A θ hA f hf, iteratedDerivationIdeal_succ_eq_supSpanDerivImage A θ hA f' hf', ih]

theorem iteratedDerivationIdeal_eq_of_succ_eq_of_le (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {r : ℕ} (f : Fin r → L)
    (hf : ∀ i, f i ∈ A) {k₀ : ℕ} (h : iteratedDerivationIdeal A θ f (k₀ + 1) = iteratedDerivationIdeal A θ f k₀) :
    ∀ n, k₀ ≤ n → iteratedDerivationIdeal A θ f n = iteratedDerivationIdeal A θ f k₀ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [iteratedDerivationIdeal_succ_eq_supSpanDerivImage A θ hA f hf, ih, ← iteratedDerivationIdeal_succ_eq_supSpanDerivImage A θ hA f hf, h]

theorem supSpanDerivImage_unit_smul (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {u : L} (hu : u ∈ A)
    (hu' : u⁻¹ ∈ A) (hu0 : u ≠ 0) (I : Ideal A) : supSpanDerivImage A (u • θ) I = supSpanDerivImage A θ I := by
  unfold supSpanDerivImage
  congr 1
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x ⟨y, hy, hx⟩
    have hθy : θ (y : L) ∈ A := hA _ y.2
    have : x = ⟨u, hu⟩ * ⟨θ y, hθy⟩ := by
      ext; rw [hx]; simp [Derivation.smul_apply, smul_eq_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨y, hy, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro x ⟨y, hy, hx⟩
    have hmem : u * θ (y : L) ∈ A := A.mul_mem hu (hA _ y.2)
    have : x = ⟨u⁻¹, hu'⟩ * ⟨u * θ y, hmem⟩ := by
      ext; rw [hx]; simp only [Subalgebra.coe_mul]; field_simp
    rw [this]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨y, hy, ?_⟩)
    simp [Derivation.smul_apply, smul_eq_mul]

theorem iteratedDerivationIdeal_unit_smul (A : Subalgebra k L) (θ : Derivation k L L) (hA : ∀ a ∈ A, θ a ∈ A) {u : L} (hu : u ∈ A)
    (hu' : u⁻¹ ∈ A) (hu0 : u ≠ 0) {r : ℕ} (f : Fin r → L) (hf : ∀ i, f i ∈ A) : ∀ n, iteratedDerivationIdeal A (u • θ) f n = iteratedDerivationIdeal A θ f n := by
  have hA' : ∀ a ∈ A, (u • θ) a ∈ A := fun a ha => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact A.mul_mem hu (hA a ha)
  intro n
  induction n with
  | zero => rw [iteratedDerivationIdeal_zero_eq_span_range A _ hA' f hf, iteratedDerivationIdeal_zero_eq_span_range A θ hA f hf]
  | succ n ih => rw [iteratedDerivationIdeal_succ_eq_supSpanDerivImage A _ hA' f hf, iteratedDerivationIdeal_succ_eq_supSpanDerivImage A θ hA f hf, ih, supSpanDerivImage_unit_smul A θ hA hu hu' hu0]

theorem iterate_derivation_algHom_comm {L₁ : Type u} [Field L₁] [Algebra k L₁] (θ₁ : Derivation k L₁ L₁) (θ : Derivation k L L)
    (φ : L₁ →ₐ[k] L) (hθ : ∀ x, θ (φ x) = φ (θ₁ x)) (j : ℕ) (x : L₁) :
    (⇑θ)^[j] (φ x) = φ ((⇑θ₁)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hθ]

theorem map_iteratedDerivationIdeal_eq_iteratedDerivationIdeal_comp {L₁ : Type u} [Field L₁] [Algebra k L₁] (A₁ : Subalgebra k L₁) (θ₁ : Derivation k L₁ L₁)
    (hA₁ : ∀ a ∈ A₁, θ₁ a ∈ A₁) (B : Subalgebra k L) (θ : Derivation k L L) (φ : L₁ →ₐ[k] L)
    (hφ : ∀ x ∈ A₁, φ x ∈ B) (hθ : ∀ x, θ (φ x) = φ (θ₁ x)) {r : ℕ} (f : Fin r → L₁) (hf : ∀ i, f i ∈ A₁) (n : ℕ) :
    Ideal.map (φ.toRingHom.restrict A₁ B hφ) (iteratedDerivationIdeal A₁ θ₁ f n) = iteratedDerivationIdeal B θ (fun i => φ (f i)) n := by
  unfold iteratedDerivationIdeal
  rw [Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨j, hj, i, hx⟩, rfl⟩
    refine ⟨j, hj, i, ?_⟩
    show φ (x : L₁) = _
    rw [hx, iterate_derivation_algHom_comm θ₁ θ φ hθ]
  · rintro ⟨j, hj, i, hy⟩
    refine ⟨⟨(⇑θ₁)^[j] (f i), derivation_iterate_mem A₁ θ₁ hA₁ j (hf i)⟩, ⟨j, hj, i, rfl⟩, ?_⟩
    apply Subtype.ext
    show φ ((⇑θ₁)^[j] (f i)) = (y : L)
    rw [hy, iterate_derivation_algHom_comm θ₁ θ φ hθ]

theorem map_iteratedDerivationIdeal_eq_iteratedDerivationIdeal_comp_of_comm_mul_unit {L₁ : Type u} [Field L₁] [Algebra k L₁] (A₁ : Subalgebra k L₁) (θ₁ : Derivation k L₁ L₁)
    (hA₁ : ∀ a ∈ A₁, θ₁ a ∈ A₁) (B : Subalgebra k L) (θ : Derivation k L L) (hB : ∀ b ∈ B, θ b ∈ B)
    (φ : L₁ →ₐ[k] L) (hφ : ∀ x ∈ A₁, φ x ∈ B) {η : L} (hη : η ∈ B) (hη' : η⁻¹ ∈ B) (hη0 : η ≠ 0)
    (hθ : ∀ x, θ (φ x) = η * φ (θ₁ x)) {r : ℕ} (f : Fin r → L₁) (hf : ∀ i, f i ∈ A₁) (n : ℕ) :
    Ideal.map (φ.toRingHom.restrict A₁ B hφ) (iteratedDerivationIdeal A₁ θ₁ f n) = iteratedDerivationIdeal B θ (fun i => φ (f i)) n := by
  set θ' : Derivation k L L := η⁻¹ • θ with hθ'
  have hB' : ∀ b ∈ B, θ' b ∈ B := fun b hb => by
    rw [hθ', Derivation.smul_apply, smul_eq_mul]; exact B.mul_mem hη' (hB b hb)
  have hθ'φ : ∀ x, θ' (φ x) = φ (θ₁ x) := fun x => by
    rw [hθ', Derivation.smul_apply, smul_eq_mul, hθ]; field_simp
  have heq : θ = η • θ' := by
    ext x; rw [Derivation.smul_apply, smul_eq_mul, hθ', Derivation.smul_apply, smul_eq_mul]; field_simp
  rw [map_iteratedDerivationIdeal_eq_iteratedDerivationIdeal_comp A₁ θ₁ hA₁ B θ' φ hφ hθ'φ f hf n, heq,
    iteratedDerivationIdeal_unit_smul B θ' hB' hη (by simpa using hη') hη0 (fun i => φ (f i)) (fun i => hφ _ (hf i)) n]

end

end Foliation.Curves.GlobalStep
