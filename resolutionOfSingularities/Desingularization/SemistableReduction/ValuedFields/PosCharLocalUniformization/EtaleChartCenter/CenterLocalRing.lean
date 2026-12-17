import Mathlib
open Polynomial IsLocalRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart

variable {O : Type*} [CommRing O] {Ω : Type u} [Field Ω] [Algebra O Ω] {w : Valuation Ω ℝ≥0}

theorem ne_zero_of_valuation {a : Ω} (h : w a = 1) : a ≠ 0 := fun e => by
  rw [e, map_zero] at h; exact zero_ne_one h

variable (w) in
def localizationAtCenter (B : Subalgebra O Ω) : Subalgebra O Ω where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', by rw [map_mul, h1, h1', one_mul],
      by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h', B.mul_mem hh hh',
      by rw [map_mul, h1, h1', one_mul], by rw [div_add_div _ _ (ne_zero_of_valuation h1) (ne_zero_of_valuation h1')]⟩
  algebraMap_mem' c := ⟨algebraMap O Ω c, B.algebraMap_mem c, 1, B.one_mem, map_one w, (div_one _).symm⟩

theorem le_centerLocalRing (B : Subalgebra O Ω) : B ≤ localizationAtCenter w B := fun f hf =>
  ⟨f, hf, 1, B.one_mem, map_one w, (div_one f).symm⟩

theorem centerLocalRing_mono {B B' : Subalgebra O Ω} (h : B ≤ B') : localizationAtCenter w B ≤ localizationAtCenter w B' := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerLocalRing_centerLocalRing (B : Subalgebra O Ω) : localizationAtCenter w (localizationAtCenter w B) = localizationAtCenter w B := by
  refine le_antisymm ?_ (le_centerLocalRing _)
  rintro _ ⟨_, ⟨g, hg, h, hh, h1, rfl⟩, _, ⟨g', hg', h', hh', h1', rfl⟩, he, rfl⟩
  have hg1 : w g' = 1 := by rw [map_div₀, h1', div_one] at he; exact he
  refine ⟨g * h', B.mul_mem hg hh', h * g', B.mul_mem hh hg', by rw [map_mul, h1, hg1, one_mul], ?_⟩
  field_simp [ne_zero_of_valuation h1, ne_zero_of_valuation h1', ne_zero_of_valuation hg1]

theorem centerLocalRing_le_centerLocalRing {B B' : Subalgebra O Ω} (h : B ≤ localizationAtCenter w B') : localizationAtCenter w B ≤ localizationAtCenter w B' :=
  (centerLocalRing_mono h).trans (centerLocalRing_centerLocalRing B').le

theorem inv_mem_centerLocalRing {B : Subalgebra O Ω} {e : Ω} (he : e ∈ localizationAtCenter w B) (h1 : w e = 1) :
    e⁻¹ ∈ localizationAtCenter w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem centerLocalRing_le_one {B : Subalgebra O Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ localizationAtCenter w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩; rw [map_div₀, h1, div_one]; exact hB g hg

theorem eq_one_of_mul_eq_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by calc (1 : ℝ≥0) = a * b := h.symm
    _ ≤ a * 1 := mul_le_mul_right hb a
    _ = a := mul_one a)

def centerIdeal (A : Subalgebra O Ω) (hA : ∀ f ∈ A, w f ≤ 1) : Ideal A where
  carrier := {a | w (a : Ω) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
    exact w.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hA _ c.2)) ha

variable {A : Subalgebra O Ω} {hA : ∀ f ∈ A, w f ≤ 1}

theorem mem_centerQuotient {a : A} : a ∈ centerIdeal A hA ↔ w (a : Ω) < 1 := Iff.rfl

instance instIsPrimeCenterIdeal : (centerIdeal A hA).IsPrime where
  ne_top' h := by
    have : (1 : A) ∈ centerIdeal A hA := h ▸ Submodule.mem_top
    simp [mem_centerQuotient] at this
  mem_or_mem' {a b} h := by
    simp only [mem_centerQuotient, Subalgebra.coe_mul, map_mul] at *
    by_contra hc
    push Not at hc
    have h1 : w (a : Ω) = 1 := le_antisymm (hA _ a.2) hc.1
    have h2 : w (b : Ω) = 1 := le_antisymm (hA _ b.2) hc.2
    rw [h1, h2, one_mul] at h
    exact lt_irrefl _ h

theorem valuation_compl (s : (centerIdeal A hA).primeCompl) : w ((s : A) : Ω) = 1 :=
  le_antisymm (hA _ (s : A).2) (not_lt.1 s.2)

theorem compl_ne_zero (s : (centerIdeal A hA).primeCompl) : ((s : A) : Ω) ≠ 0 := ne_zero_of_valuation (valuation_compl s)

variable (A hA) in
noncomputable def chartHom : Localization.AtPrime (centerIdeal A hA) →+* Ω :=
  IsLocalization.lift (M := (centerIdeal A hA).primeCompl) (g := A.val.toRingHom)
    (fun s => isUnit_iff_ne_zero.2 (compl_ne_zero s))

theorem embedding_algebraMap (a : A) : chartHom A hA (algebraMap A _ a) = a := IsLocalization.lift_eq _ _

theorem embedding_mk (a : A) (s : (centerIdeal A hA).primeCompl) :
    chartHom A hA (IsLocalization.mk' _ a s) = (a : Ω) / ((s : A) : Ω) := by
  rw [chartHom, IsLocalization.lift_mk'_spec]
  simp [mul_div_cancel₀ _ (compl_ne_zero s)]

theorem embedding_mem_center (y : Localization.AtPrime (centerIdeal A hA)) : chartHom A hA y ∈ localizationAtCenter w A := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y
  rw [embedding_mk]
  exact ⟨a, a.2, s, (s : A).2, valuation_compl s, rfl⟩

theorem exists_embedding {f : Ω} (hf : f ∈ localizationAtCenter w A) : ∃ y, chartHom A hA y = f := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  have hs : (⟨h, hh⟩ : A) ∈ (centerIdeal A hA).primeCompl := by
    show (⟨h, hh⟩ : A) ∉ centerIdeal A hA
    rw [mem_centerQuotient]; simp [h1]
  exact ⟨IsLocalization.mk' _ (⟨g, hg⟩ : A) ⟨_, hs⟩, by rw [embedding_mk]⟩

theorem embedding_injective : Function.Injective (chartHom A hA) := by
  intro y y' h
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y
  obtain ⟨⟨a', s'⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y'
  rw [embedding_mk, embedding_mk, div_eq_div_iff (compl_ne_zero s) (compl_ne_zero s')] at h
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  apply Subtype.ext
  simpa [mul_comm] using h

theorem mem_maximalIdeal_iff (y : Localization.AtPrime (centerIdeal A hA)) :
    y ∈ maximalIdeal (Localization.AtPrime (centerIdeal A hA)) ↔ w (chartHom A hA y) < 1 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal A hA).primeCompl y
  dsimp only
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := Localization.AtPrime (centerIdeal A hA)) (I := centerIdeal A hA),
    embedding_mk, map_div₀, valuation_compl s, div_one]
  rfl

theorem isSeparable_of_isRoot {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L} {G : K[X]}
    (h0 : aeval x G = 0) (h1 : aeval x (derivative G) ≠ 0) : IsSeparable K x := by
  have hG : G ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral K x := (IsAlgebraic.isIntegral ⟨G, hG, h0⟩)
  obtain ⟨h, rfl⟩ := minpoly.dvd K x h0
  unfold IsSeparable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd
  apply h1
  simp [derivative_mul, hd, minpoly.aeval]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
