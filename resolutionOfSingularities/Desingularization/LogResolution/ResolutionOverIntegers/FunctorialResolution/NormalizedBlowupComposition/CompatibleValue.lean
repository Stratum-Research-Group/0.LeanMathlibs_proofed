import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift

open Ideal

section

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem eq_of_mul_left_eq_of_mem_nonZeroDivisors {f x y : C} (hf : f ∈ nonZeroDivisors C) (h : f * x = f * y) : x = y := by
  have : f * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hf) _ this)

theorem eq_of_forall_mul_map_eq (γ : A →+* C) (𝔞 : Ideal A) {f : C} (hf : f ∈ nonZeroDivisors C)
    (h𝔞 : 𝔞.map γ = Ideal.span {f}) {x y : C} (hxy : ∀ α ∈ 𝔞, x * γ α = y * γ α) : x = y := by
  have hmem : f ∈ 𝔞.map γ := h𝔞 ▸ Ideal.subset_span (Set.mem_singleton f)
  let M : Ideal C :=
    { carrier := {z | x * z = y * z}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [mul_add, mul_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := by
        intro c z hz
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
        rw [mul_left_comm, hz, mul_left_comm] }
  have hle : 𝔞.map γ ≤ M := Ideal.map_le_iff_le_comap.mpr (fun α hα => hxy α hα)
  have hf' : x * f = y * f := hle hmem
  exact eq_of_mul_left_eq_of_mem_nonZeroDivisors hf (by rw [mul_comm f x, mul_comm f y, hf'])

def IsCompatibleValue (ι : A →+* B) (γ : A →+* C) (𝔞 : Ideal A) (b : B) (t : C) : Prop :=
  ∀ α ∈ 𝔞, ∀ β, b * ι α = ι β → t * γ α = γ β

variable (ι : A →+* B) (γ : A →+* C) (𝔞 : Ideal A)

theorem isCompatibleValue_unique (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β) {f : C}
    (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) {b : B} {t t' : C}
    (ht : IsCompatibleValue ι γ 𝔞 b t) (ht' : IsCompatibleValue ι γ 𝔞 b t') : t = t' := by
  refine eq_of_forall_mul_map_eq γ 𝔞 hf h𝔞 (fun α hα => ?_)
  obtain ⟨β, -, hβ⟩ := hmod b α hα
  rw [ht α hα β hβ, ht' α hα β hβ]

theorem exists_isCompatibleValue (hι : Function.Injective ι) (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β)
    {f : C} (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) (b : B) :
    ∃ t, IsCompatibleValue ι γ 𝔞 b t := by
  choose β hβ𝔞 hbβ using hmod b
  have hs : ∀ α (hα : α ∈ 𝔞), ∃ s, γ (β α hα) = f * s := by
    intro α hα
    have : γ (β α hα) ∈ Ideal.span {f} := h𝔞 ▸ Ideal.mem_map_of_mem γ (hβ𝔞 α hα)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨s, by rw [← hs, mul_comm]⟩
  choose s hs using hs
  have hcross : ∀ α (hα : α ∈ 𝔞) α' (hα' : α' ∈ 𝔞), s α hα * γ α' = s α' hα' * γ α := by
    intro α hα α' hα'
    have hA : β α hα * α' = β α' hα' * α := by
      apply hι
      rw [map_mul, map_mul, ← hbβ α hα, ← hbβ α' hα']
      ring
    apply eq_of_mul_left_eq_of_mem_nonZeroDivisors hf
    rw [← mul_assoc, ← mul_assoc, ← hs α hα, ← hs α' hα', ← map_mul, ← map_mul, hA]
  let M : Ideal C :=
    { carrier := {z | ∃ w, ∀ α (hα : α ∈ 𝔞), z * s α hα = w * γ α}
      add_mem' := by
        rintro a c ⟨w₁, h₁⟩ ⟨w₂, h₂⟩
        exact ⟨w₁ + w₂, fun α hα => by rw [add_mul, add_mul, h₁ α hα, h₂ α hα]⟩
      zero_mem' := ⟨0, fun α hα => by simp⟩
      smul_mem' := by
        rintro c z ⟨w, h⟩
        exact ⟨c * w, fun α hα => by rw [smul_eq_mul, mul_assoc, h α hα, mul_assoc]⟩ }
  have hle : 𝔞.map γ ≤ M := by
    refine Ideal.map_le_iff_le_comap.mpr (fun α' hα' => ?_)
    exact ⟨s α' hα', fun α hα => by rw [mul_comm, hcross α hα α' hα']⟩
  have hfM : f ∈ M := hle (h𝔞 ▸ Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨w, hw⟩ := hfM
  refine ⟨w, fun α hα β' hb => ?_⟩
  have hβ' : β' = β α hα := hι (by rw [← hb, hbβ α hα])
  rw [hβ', ← hw α hα, hs α hα]

theorem exists_ringHom_comp_eq (hι : Function.Injective ι) (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β)
    {f : C} (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) :
    ∃ φ : B →+* C, φ.comp ι = γ := by
  choose t ht using exists_isCompatibleValue ι γ 𝔞 hι hmod hf h𝔞
  have U := fun {b : B} {x y : C} (hx : IsCompatibleValue ι γ 𝔞 b x) (hy : IsCompatibleValue ι γ 𝔞 b y) =>
    isCompatibleValue_unique ι γ 𝔞 hmod hf h𝔞 hx hy
  have rel_one : IsCompatibleValue ι γ 𝔞 1 1 := by
    intro α hα β hb
    have : α = β := hι (by rw [← hb, one_mul])
    rw [one_mul, this]
  have rel_zero : IsCompatibleValue ι γ 𝔞 0 0 := by
    intro α hα β hb
    have : β = 0 := hι (by rw [← hb, zero_mul, map_zero])
    rw [zero_mul, this, map_zero]
  have rel_mul : ∀ b b', IsCompatibleValue ι γ 𝔞 (b * b') (t b * t b') := by
    intro b b' α hα β hb
    obtain ⟨β', hβ'𝔞, hβ'⟩ := hmod b' α hα
    have h1 := ht b' α hα β' hβ'
    have h2 := ht b β' hβ'𝔞 β (by rw [← hβ', ← mul_assoc, hb])
    rw [mul_assoc, h1, h2]
  have rel_add : ∀ b b', IsCompatibleValue ι γ 𝔞 (b + b') (t b + t b') := by
    intro b b' α hα β hb
    obtain ⟨β₁, -, h₁⟩ := hmod b α hα
    obtain ⟨β₂, -, h₂⟩ := hmod b' α hα
    have : β = β₁ + β₂ := hι (by rw [← hb, map_add, ← h₁, ← h₂, add_mul])
    rw [add_mul, ht b α hα β₁ h₁, ht b' α hα β₂ h₂, this, map_add]
  have rel_ι : ∀ x, IsCompatibleValue ι γ 𝔞 (ι x) (γ x) := by
    intro x α hα β hb
    have : β = x * α := hι (by rw [← hb, map_mul])
    rw [this, map_mul]
  refine ⟨{ toFun := t
            map_one' := U (ht 1) rel_one
            map_mul' := fun b b' => U (ht (b * b')) (rel_mul b b')
            map_zero' := U (ht 0) rel_zero
            map_add' := fun b b' => U (ht (b + b')) (rel_add b b') }, ?_⟩
  ext x
  exact U (ht (ι x)) (rel_ι x)

theorem ringHom_ext_of_comp_eq (hmod : ∀ b : B, ∀ α ∈ 𝔞, ∃ β ∈ 𝔞, b * ι α = ι β)
    {f : C} (hf : f ∈ nonZeroDivisors C) (h𝔞 : 𝔞.map γ = Ideal.span {f}) (φ₁ φ₂ : B →+* C)
    (h₁ : φ₁.comp ι = γ) (h₂ : φ₂.comp ι = γ) : φ₁ = φ₂ := by
  have R : ∀ φ : B →+* C, φ.comp ι = γ → ∀ b, IsCompatibleValue ι γ 𝔞 b (φ b) := by
    intro φ hφ b α hα β hb
    rw [← hφ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, hb]
  ext b
  exact isCompatibleValue_unique ι γ 𝔞 hmod hf h𝔞 (R φ₁ h₁ b) (R φ₂ h₂ b)

end

section

variable {R : Type*} [CommRing R]

theorem exists_local_generator_of_mul_eq_span_singleton {L : Type*} [CommRing L] [IsLocalRing L] (γ : R →+* L) (I J : Ideal R) {f : R}
    (hf : f ∈ nonZeroDivisors R) (hMulEqSpan : I * J = Ideal.span {f}) :
    ∃ u a, IsUnit (γ u) ∧ a ∈ J ∧ (∀ z ∈ J, ∃ e, u * z = a * e) ∧ (∀ y, a * y = 0 → u * y = 0) := by
  let G : Set R := {c | ∃ x ∈ I, ∃ y ∈ J, f * c = x * y}
  have hle : I * J ≤ Ideal.span {f} * Ideal.span G := by
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    have : x * y ∈ Ideal.span {f} := hMulEqSpan ▸ Ideal.mul_mem_mul hx hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨c, Ideal.subset_span ⟨x, hx, y, hy, by rw [mul_comm, hc]⟩, by rw [mul_comm, hc]⟩
  have hfm : f ∈ Ideal.span {f} * Ideal.span G := hle (hMulEqSpan ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨d, hd, hfd⟩ := Ideal.mem_span_singleton_mul.mp hfm
  have hd1 : d = 1 := eq_of_mul_left_eq_of_mem_nonZeroDivisors hf (by rw [hfd, mul_one])
  rw [hd1] at hd
  obtain ⟨c, ⟨x, hx, y, hy, hc⟩, hcu⟩ : ∃ c ∈ G, IsUnit (γ c) := by
    by_contra hcon
    push Not at hcon
    have : Ideal.span G ≤ (IsLocalRing.maximalIdeal L).comap γ :=
      Ideal.span_le.mpr fun c hcG => (IsLocalRing.mem_maximalIdeal _).mpr (hcon c hcG)
    have h1 := this hd
    rw [Ideal.mem_comap, map_one] at h1
    exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one
  refine ⟨c, y, hcu, hy, fun z hz => ?_, fun w hw => ?_⟩
  · have : x * z ∈ Ideal.span {f} := hMulEqSpan ▸ Ideal.mul_mem_mul hx hz
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp this
    refine ⟨e, eq_of_mul_left_eq_of_mem_nonZeroDivisors hf ?_⟩
    calc f * (c * z) = (f * c) * z := by ring
      _ = y * (x * z) := by rw [hc]; ring
      _ = f * (y * e) := by rw [← he]; ring
  · apply eq_of_mul_left_eq_of_mem_nonZeroDivisors hf
    calc f * (c * w) = x * (y * w) := by rw [← mul_assoc, hc]; ring
      _ = f * 0 := by rw [hw]; ring

variable {S : Type*} [CommRing S] [Algebra R S]

theorem algebraMap_mem_nonZeroDivisors_of_away (u : R) [IsLocalization.Away u S] (a : R) (ha : ∀ y, a * y = 0 → u * y = 0) :
    algebraMap R S a ∈ nonZeroDivisors S := by
  refine mem_nonZeroDivisors_iff_right.mpr fun z hz => ?_
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers u) z
  have h0 : algebraMap R S (x * a) = 0 := by
    rw [map_mul, ← hxs, mul_right_comm, hz, zero_mul]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) S _).mp h0
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  have hux : u * (u ^ k * x) = 0 := ha _ (by rw [← hm0]; ring)
  have hx0 : algebraMap R S x = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers u) S _).mpr
      ⟨⟨u ^ (k + 1), Submonoid.pow_mem _ (Submonoid.mem_powers u) _⟩, by
        show u ^ (k + 1) * x = 0
        rw [← hux]; ring⟩
  have hsu : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  rw [hx0] at hxs
  exact (hsu.mul_left_eq_zero).mp hxs

theorem map_eq_span_singleton_of_away (u : R) [IsLocalization.Away u S] (J : Ideal R) (a : R) (haJ : a ∈ J)
    (h : ∀ z ∈ J, ∃ e, u * z = a * e) :
    J.map (algebraMap R S) = Ideal.span {algebraMap R S a} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ haJ)))
  obtain ⟨e, he⟩ := h z hz
  obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := S) u
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  refine ⟨algebraMap R S e * ↑v⁻¹, ?_⟩
  have : algebraMap R S u * algebraMap R S z = algebraMap R S a * algebraMap R S e := by
    rw [← map_mul, ← map_mul, he]
  rw [← hv] at this
  calc algebraMap R S e * ↑v⁻¹ * algebraMap R S a
      = ↑v⁻¹ * (algebraMap R S a * algebraMap R S e) := by ring
    _ = ↑v⁻¹ * (↑v * algebraMap R S z) := by rw [this]
    _ = algebraMap R S z := by rw [← mul_assoc, Units.inv_mul, one_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift
