import Mathlib
namespace Desingularization.FunctorialResolution.BlowupLifting

open Ideal

section

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem cancel_left_of_mem_nonZeroDivisors {f x y : C} (hf : f ∈ nonZeroDivisors C) (h : f * x = f * y) : x = y := by
  exact (mul_cancel_left_mem_nonZeroDivisors hf).mp h

theorem eq_of_mul_map_eq (γ : A →+* C) (𝔞 : Ideal A) {f : C} (hf : f ∈ nonZeroDivisors C)
    (h𝔞 : 𝔞.map γ = Ideal.span {f}) {x y : C} (hxy : ∀ α ∈ 𝔞, x * γ α = y * γ α) : x = y := by
  have hfm : f ∈ Ideal.span (γ '' (𝔞 : Set A)) := by
    change f ∈ 𝔞.map γ
    rw [h𝔞]
    exact Ideal.mem_span_singleton_self f
  have key' : ∀ z ∈ Ideal.span (γ '' (𝔞 : Set A)), x * z = y * z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨α, hα, rfl⟩ := hz
      exact hxy α hα
    | zero => simp
    | add z w _ _ hz hw => rw [mul_add, mul_add, hz, hw]
    | smul c z _ hz =>
      rw [smul_eq_mul, mul_left_comm, hz, mul_left_comm]
  have key := key' f hfm
  apply cancel_left_of_mem_nonZeroDivisors hf
  rw [mul_comm f x, mul_comm f y]
  exact key

def IsLiftValue (ι : A →+* B) (γ : A →+* C) (𝔞 : Ideal A) (b : B) (t : C) : Prop :=
  ∀ α ∈ 𝔞, ∀ β, b * ι α = ι β → t * γ α = γ β

variable (ι : A →+* B) (γ : A →+* C) (𝔞 : Ideal A)

theorem isLiftValue_unique (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β) {f : C}
    (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) {b : B} {t t' : C}
    (ht : IsLiftValue ι γ 𝔞 b t) (ht' : IsLiftValue ι γ 𝔞 b t') : t = t' := by
  apply eq_of_mul_map_eq γ 𝔞 hf h𝔞
  intro α hα
  obtain ⟨β, -, hβ⟩ := hmod b α hα
  rw [ht α hα β hβ, ht' α hα β hβ]

theorem isLiftValue_exists (hι : Function.Injective ι) (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β)
    {f : C} (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) (b : B) :
    ∃ t, IsLiftValue ι γ 𝔞 b t := by
  have hfm : f ∈ Ideal.span (γ '' (𝔞 : Set A)) := by
    change f ∈ 𝔞.map γ
    rw [h𝔞]
    exact Ideal.mem_span_singleton_self f
  have key' : ∀ s ∈ Ideal.span (γ '' (𝔞 : Set A)),
      ∃ u ∈ 𝔞.map γ, ∀ α ∈ 𝔞, ∀ β, b * ι α = ι β → u * γ α = s * γ β := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨α₀, hα₀, rfl⟩ := hz
      obtain ⟨β₀, hβ₀, hb₀⟩ := hmod b α₀ hα₀
      refine ⟨γ β₀, Ideal.mem_map_of_mem γ hβ₀, ?_⟩
      intro α _ β hb
      have hAB : β₀ * α = α₀ * β := by
        apply hι
        rw [map_mul, map_mul, ← hb₀, ← hb]
        ring
      rw [← map_mul, ← map_mul, hAB]
    | zero => exact ⟨0, Ideal.zero_mem _, fun α _ β _ => by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨u, hu, hu'⟩ := hz
      obtain ⟨v, hv, hv'⟩ := hw
      refine ⟨u + v, Ideal.add_mem _ hu hv, fun α hα β hb => ?_⟩
      rw [add_mul, add_mul, hu' α hα β hb, hv' α hα β hb]
    | smul c z _ hz =>
      obtain ⟨u, hu, hu'⟩ := hz
      refine ⟨c * u, Ideal.mul_mem_left _ c hu, fun α hα β hb => ?_⟩
      rw [smul_eq_mul, mul_assoc, hu' α hα β hb, mul_assoc]
  obtain ⟨u, hu, hu'⟩ := key' f hfm
  rw [h𝔞, Ideal.mem_span_singleton'] at hu
  obtain ⟨t, rfl⟩ := hu
  refine ⟨t, fun α hα β hb => ?_⟩
  apply cancel_left_of_mem_nonZeroDivisors hf
  rw [← hu' α hα β hb]
  ring

theorem exists_ringHom_comp_eq (hι : Function.Injective ι) (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β)
    {f : C} (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) :
    ∃ φ : B →+* C, φ.comp ι = γ := by
  classical
  have hex := isLiftValue_exists ι γ 𝔞 hι hmod hf h𝔞
  let g : B → C := fun b => Classical.choose (hex b)
  have hg : ∀ b, IsLiftValue ι γ 𝔞 b (g b) := fun b => Classical.choose_spec (hex b)
  have huniq : ∀ b t, IsLiftValue ι γ 𝔞 b t → g b = t := fun b t ht =>
    isLiftValue_unique ι γ 𝔞 hmod hf h𝔞 (hg b) ht
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · apply huniq
    intro α _ β h
    rw [one_mul] at h
    rw [one_mul, hι h]
  · intro b b'
    apply huniq
    intro α hα β h
    obtain ⟨β₁, hβ₁, h₁⟩ := hmod b' α hα
    have h₂ : b * ι β₁ = ι β := by rw [← h₁, ← mul_assoc, h]
    rw [mul_assoc, hg b' α hα β₁ h₁, hg b β₁ hβ₁ β h₂]
  · apply huniq
    intro α _ β h
    rw [zero_mul, ← map_zero ι] at h
    rw [zero_mul, ← hι h, map_zero]
  · intro b b'
    apply huniq
    intro α hα β h
    obtain ⟨β₁, _, h₁⟩ := hmod b α hα
    obtain ⟨β₂, _, h₂⟩ := hmod b' α hα
    have h₃ : β = β₁ + β₂ := by
      apply hι
      rw [map_add, ← h₁, ← h₂, ← add_mul, h]
    rw [add_mul, hg b α hα β₁ h₁, hg b' α hα β₂ h₂, h₃, map_add]
  · ext a
    apply huniq
    intro α _ β h
    have h' : a * α = β := by
      apply hι
      rw [map_mul, h]
    rw [← h', map_mul]

theorem ringHom_ext_of_map_eq_span (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β)
    {f : C} (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) (φ₁ φ₂ : B →+* C)
    (h₁ : φ₁.comp ι = γ) (h₂ : φ₂.comp ι = γ) : φ₁ = φ₂ := by
  have hlift : ∀ φ : B →+* C, φ.comp ι = γ → ∀ b, IsLiftValue ι γ 𝔞 b (φ b) := by
    intro φ hφ b α _ β h
    rw [← hφ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h]
  ext b
  exact isLiftValue_unique ι γ 𝔞 hmod hf h𝔞 (hlift φ₁ h₁ b) (hlift φ₂ h₂ b)

end

section

variable {R : Type*} [CommRing R]

theorem exists_local_generator_of_mul_eq_span {L : Type*} [CommRing L] [IsLocalRing L] (γ : R →+* L) (I J : Ideal R) {f : R}
    (hf : f ∈ nonZeroDivisors R) (hIJ : I * J = Ideal.span {f}) :
    ∃ u a, IsUnit (γ u) ∧ a ∈ J ∧ (∀ z ∈ J, ∃ e, u * z = a * e) ∧ (∀ y, a * y = 0 → u * y = 0) := by
  by_contra hcon
  set N : Ideal R := (IsLocalRing.maximalIdeal L).comap γ with hN
  have hle : I * J ≤ Ideal.span {f} * N := by
    rw [Ideal.mul_le]
    intro x hx y hy
    have hxy : x * y ∈ Ideal.span {f} := hIJ ▸ Ideal.mul_mem_mul hx hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxy
    by_cases hu : IsUnit (γ c)
    · exfalso
      refine hcon ⟨c, y, hu, hy, ?_, ?_⟩
      · intro z hz
        have hxz : x * z ∈ Ideal.span {f} := hIJ ▸ Ideal.mul_mem_mul hx hz
        obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hxz
        refine ⟨e, cancel_left_of_mem_nonZeroDivisors hf ?_⟩
        linear_combination z * hc - y * he
      · intro t ht
        apply cancel_left_of_mem_nonZeroDivisors hf
        linear_combination t * hc + x * ht
    · have hcN : c ∈ N := by
        rw [hN, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
        exact hu
      rw [← hc, mul_comm c f]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) hcN
  have hf' : f ∈ Ideal.span {f} * N := hle (hIJ ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨n, hn, hfn⟩ := Ideal.mem_span_singleton_mul.mp hf'
  have h1 : n = 1 := cancel_left_of_mem_nonZeroDivisors hf (by rw [hfn, mul_one])
  rw [h1, hN, Ideal.mem_comap, map_one] at hn
  exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top ((Ideal.eq_top_iff_one _).mpr hn)

variable {S : Type*} [CommRing S] [Algebra R S]

theorem algebraMap_mem_nonZeroDivisors_of_away (u : R) [IsLocalization.Away u S] (a : R) (ha : ∀ y, a * y = 0 → u * y = 0) :
    algebraMap R S a ∈ nonZeroDivisors S := by
  have hright : ∀ s : S, s * algebraMap R S a = 0 → s = 0 := by
    intro s hs
    obtain ⟨⟨x, m⟩, hxm⟩ := IsLocalization.surj (Submonoid.powers u) s
    have hx0 : algebraMap R S (x * a) = 0 := by
      rw [map_mul, ← hxm, mul_right_comm, hs, zero_mul]
    obtain ⟨⟨k, hk⟩, hk0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) S _).mp hx0
    have hk1 : u * (k * x) = 0 := ha _ (by simp only at hk0; linear_combination hk0)
    have hux : algebraMap R S x = 0 := by
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers u) S]
      obtain ⟨n, rfl⟩ := hk
      refine ⟨⟨u ^ (n + 1), n + 1, rfl⟩, ?_⟩
      simp only
      linear_combination hk1
    have hunit : IsUnit (algebraMap R S (m : R)) := IsLocalization.map_units S m
    rw [hux] at hxm
    exact (hunit.mul_left_eq_zero).mp hxm
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun s hs => hright s (by rw [mul_comm]; exact hs), hright⟩

theorem map_eq_span_of_away (u : R) [IsLocalization.Away u S] (J : Ideal R) (a : R) (haJ : a ∈ J)
    (h : ∀ z ∈ J, ∃ e, u * z = a * e) :
    J.map (algebraMap R S) = Ideal.span {algebraMap R S a} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    obtain ⟨e, he⟩ := h z hz
    have hu : IsUnit (algebraMap R S u) := IsLocalization.Away.algebraMap_isUnit u
    rw [← hu.dvd_mul_left, ← map_mul, he, map_mul]
    exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ haJ

end

end Desingularization.FunctorialResolution.BlowupLifting
