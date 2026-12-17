import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A P a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) :
    IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localizationAt _ P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isLocalization_atPrime_localizationAt {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) :
    @IsLocalization.AtPrime A _ (localizationAt A P) _
      (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra P hp := by
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt_of_not_mem y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

theorem isNoetherianRing_localizationAt {A : Subalgebra k K} [IsNoetherianRing A] {P : Ideal A} (hp : P.IsPrime) :
    IsNoetherianRing (localizationAt A P) := by
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  haveI := isLocalization_atPrime_localizationAt hp
  exact IsLocalization.isNoetherianRing P.primeCompl (localizationAt A P) inferInstance

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {r x : K} (hr : r ∈ O) (hx : x ∈ nonUnitsIn O) :
    r * x ∈ nonUnitsIn O := by
  refine ⟨mul_mem hr hx.1, fun hu => hx.2 ⟨hx.1, fun h0 => hu.2.1 (by rw [h0, mul_zero]), ?_⟩⟩
  have hr0 : r ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
  have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
  have : x⁻¹ = r * (r * x)⁻¹ := by field_simp
  rw [this]
  exact mul_mem hr hu.2.2

theorem isUnitIn_pow {O : Subalgebra k K} {x : K} (hx : IsUnitIn O x) (n : ℕ) : IsUnitIn O (x ^ n) :=
  ⟨pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact pow_mem hx.2.2 n⟩

theorem mem_nonUnitsIn_of_pow_mem {O : Subalgebra k K} {x : K} (hx : x ∈ O) {n : ℕ} (h : x ^ n ∈ nonUnitsIn O) :
    x ∈ nonUnitsIn O :=
  ⟨hx, fun hu => h.2 (isUnitIn_pow hu n)⟩

theorem isUnitIn_mul {O : Subalgebra k K} {x y : K} (hx : IsUnitIn O x) (hy : IsUnitIn O y) : IsUnitIn O (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem add_mem_nonUnitsIn {O : Subalgebra k K} (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) {x y : K} (hx : x ∈ nonUnitsIn O)
    (hy : y ∈ nonUnitsIn O) : x + y ∈ nonUnitsIn O := by
  refine ⟨add_mem hx.1 hy.1, fun hu => ?_⟩
  by_cases hx0 : x = 0
  · exact hy.2 (by rw [hx0, zero_add] at hu; exact hu)
  by_cases hy0 : y = 0
  · exact hx.2 (by rw [hy0, add_zero] at hu; exact hu)
  have hs : x + y ≠ 0 := hu.2.1
  rcases hv (x * y⁻¹) with h | h
  · apply hy.2
    refine ⟨hy.1, hy0, ?_⟩
    have : y⁻¹ = (x * y⁻¹ + 1) * (x + y)⁻¹ := by field_simp
    rw [this]
    exact mul_mem (add_mem h (one_mem _)) hu.2.2
  · apply hx.2
    refine ⟨hx.1, hx0, ?_⟩
    rw [mul_inv, inv_inv] at h
    have : x⁻¹ = (1 + x⁻¹ * y) * (x + y)⁻¹ := by field_simp
    rw [this]
    exact mul_mem (add_mem (one_mem _) h) hu.2.2

theorem spanIn_subset_nonUnitsIn {O : Subalgebra k K} (hv : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) {T : Set K}
    (hT : T ⊆ nonUnitsIn O) : spanIn O T ⊆ nonUnitsIn O := by
  intro f hf
  change f ∈ Submodule.span O T at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy => exact add_mem_nonUnitsIn hv hx hy
  | smul a x _ hx => exact mul_mem_nonUnitsIn a.2 hx

theorem exists_pow_div_mem_of_isDVRSubalgebra {O : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) {x t : K} (hx : x ∈ nonUnitsIn O)
    (ht : t ∈ O) (ht0 : t ≠ 0) : ∃ m : ℕ, x ^ m / t ∈ O := by
  by_contra h
  push Not at h
  have hx0 : x ≠ 0 := fun h0 => h 1 (by rw [h0, pow_one, zero_div]; exact zero_mem _)
  have : IsNoetherianRing O := hO.2.1
  let I : Ideal O := Ideal.span {⟨x, hx.1⟩}
  have hI : I ≠ ⊤ := by
    intro hT
    have h1 : (1 : O) ∈ I := hT ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
    apply hx.2
    refine ⟨hx.1, hx0, ?_⟩
    have : x⁻¹ = (a : K) := by
      have := congrArg Subtype.val ha
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      field_simp
      rw [mul_comm]
      exact this.symm
    rw [this]
    exact a.2
  have hmem : (⟨t, ht⟩ : O) ∈ ⨅ m : ℕ, I ^ m := by
    rw [Submodule.mem_iInf]
    intro m
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    have hq : t / x ^ m ∈ O := by
      rcases hO.1 (x ^ m / t) with h' | h'
      · exact absurd h' (h m)
      · rwa [inv_div] at h'
    refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, SubmonoidClass.mk_pow]
    field_simp
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI, Ideal.mem_bot] at hmem
  exact ht0 (congrArg Subtype.val hmem)

theorem eq_of_le_of_isDVRSubalgebra {O O' : Subalgebra k K} (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O)
    (hO' : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O') (hle : O ≤ O') : O = O' := by
  refine le_antisymm hle fun x hx' => ?_
  by_contra hx
  obtain ⟨z, hz⟩ := hO'.2.2
  apply hz
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ zero_mem _)
  have hxi : x⁻¹ ∈ O := (hO.1 x).resolve_left hx
  have hxn : x⁻¹ ∈ nonUnitsIn O := ⟨hxi, fun hu => hx (by have := hu.2.2; rwa [inv_inv] at this)⟩
  by_cases hzO : z ∈ O
  · exact hle hzO
  have hzi : z⁻¹ ∈ O := (hO.1 z).resolve_left hzO
  have hz0 : z ≠ 0 := fun h0 => hzO (h0 ▸ zero_mem _)
  obtain ⟨m, hm⟩ := exists_pow_div_mem_of_isDVRSubalgebra hO hxn hzi (inv_ne_zero hz0)
  have : z = x⁻¹ ^ m / z⁻¹ * x ^ m := by
    rw [inv_pow, div_inv_eq_mul]
    field_simp
  rw [this]
  exact mul_mem (hle hm) (pow_mem hx' m)

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
