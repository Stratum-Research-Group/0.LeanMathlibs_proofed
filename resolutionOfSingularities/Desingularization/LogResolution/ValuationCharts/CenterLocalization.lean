import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open Polynomial IsLocalRing
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eq_one_of_mul_eq_one_of_le_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by calc (1 : ℝ≥0) = a * b := h.symm
    _ ≤ a * 1 := mul_le_mul_right hb a
    _ = a := mul_one a)

def centerIdeal (A : Subalgebra k Ω) (hA : ∀ f ∈ A, w f ≤ 1) : Ideal A where
  carrier := {a | w (a : Ω) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
    exact w.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hA _ c.2)) ha

variable {A : Subalgebra k Ω} {hA : ∀ f ∈ A, w f ≤ 1}

theorem mem_centerIdeal_iff {a : A} : a ∈ centerIdeal A hA ↔ w (a : Ω) < 1 := Iff.rfl

instance instIsPrimeCenterIdeal : (centerIdeal A hA).IsPrime where
  ne_top' h := by
    have : (1 : A) ∈ centerIdeal A hA := h ▸ Submodule.mem_top
    simp [mem_centerIdeal_iff] at this
  mem_or_mem' {a b} h := by
    simp only [mem_centerIdeal_iff, Subalgebra.coe_mul, map_mul] at *
    by_contra hc
    push Not at hc
    have h1 : w (a : Ω) = 1 := le_antisymm (hA _ a.2) hc.1
    have h2 : w (b : Ω) = 1 := le_antisymm (hA _ b.2) hc.2
    rw [h1, h2, one_mul] at h
    exact lt_irrefl _ h

theorem valuation_primeCompl_eq_one (s : (centerIdeal A hA).primeCompl) : w ((s : A) : Ω) = 1 :=
  le_antisymm (hA _ (s : A).2) (not_lt.1 s.2)

theorem coe_primeCompl_ne_zero (s : (centerIdeal A hA).primeCompl) : ((s : A) : Ω) ≠ 0 := by
  intro h
  have := valuation_primeCompl_eq_one s
  rw [h, map_zero] at this
  exact zero_ne_one this

noncomputable def liftLocalizationAtCenterIdeal (A : Subalgebra k Ω) (hA : ∀ f ∈ A, w f ≤ 1) :
    Localization.AtPrime (centerIdeal A hA) →+* Ω :=
  IsLocalization.lift (M := (centerIdeal A hA).primeCompl) (g := A.val.toRingHom)
    (fun s => isUnit_iff_ne_zero.2 (coe_primeCompl_ne_zero s))

theorem centerLocalizationLift_algebraMap (a : A) : liftLocalizationAtCenterIdeal A hA (algebraMap A _ a) = a := IsLocalization.lift_eq _ _

theorem centerLocalizationLift_mk_eq_div (a : A) (s : (centerIdeal A hA).primeCompl) :
    liftLocalizationAtCenterIdeal A hA (IsLocalization.mk' _ a s) = (a : Ω) / ((s : A) : Ω) := by
  rw [liftLocalizationAtCenterIdeal, IsLocalization.lift_mk'_spec]
  simp [mul_div_cancel₀ _ (coe_primeCompl_ne_zero s)]

theorem centerLocalizationLift_mem_centerSubalgebra (y : Localization.AtPrime (centerIdeal A hA)) : liftLocalizationAtCenterIdeal A hA y ∈ centerSubalgebra w A := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y
  rw [centerLocalizationLift_mk_eq_div]
  exact ⟨a, a.2, s, (s : A).2, valuation_primeCompl_eq_one s, rfl⟩

theorem exists_centerLocalizationLift_eq {f : Ω} (hf : f ∈ centerSubalgebra w A) : ∃ y, liftLocalizationAtCenterIdeal A hA y = f := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  have hs : (⟨h, hh⟩ : A) ∈ (centerIdeal A hA).primeCompl := by
    show (⟨h, hh⟩ : A) ∉ centerIdeal A hA
    rw [mem_centerIdeal_iff]; simp [h1]
  exact ⟨IsLocalization.mk' _ (⟨g, hg⟩ : A) ⟨_, hs⟩, by rw [centerLocalizationLift_mk_eq_div]⟩

theorem centerLocalizationLift_injective : Function.Injective (liftLocalizationAtCenterIdeal A hA) := by
  intro y y' h
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y
  obtain ⟨⟨a', s'⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y'
  rw [centerLocalizationLift_mk_eq_div, centerLocalizationLift_mk_eq_div, div_eq_div_iff (coe_primeCompl_ne_zero s) (coe_primeCompl_ne_zero s')] at h
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  apply Subtype.ext
  simpa [mul_comm] using h

theorem mem_maximalIdeal_iff_valuation_lt_one (y : Localization.AtPrime (centerIdeal A hA)) :
    y ∈ maximalIdeal (Localization.AtPrime (centerIdeal A hA)) ↔ w (liftLocalizationAtCenterIdeal A hA y) < 1 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y
  dsimp only
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := Localization.AtPrime (centerIdeal A hA))
    (I := centerIdeal A hA), centerLocalizationLift_mk_eq_div, map_div₀, valuation_primeCompl_eq_one s, div_one]
  rfl

theorem isSeparable_of_aeval_derivative_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L} {G : K[X]}
    (h0 : aeval x G = 0) (h1 : aeval x (derivative G) ≠ 0) : IsSeparable K x := by
  have hG : G ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral K x := (IsAlgebraic.isIntegral ⟨G, hG, h0⟩)
  obtain ⟨h, rfl⟩ := minpoly.dvd K x h0
  unfold IsSeparable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd
  apply h1
  simp [derivative_mul, hd, minpoly.aeval]

end Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization
