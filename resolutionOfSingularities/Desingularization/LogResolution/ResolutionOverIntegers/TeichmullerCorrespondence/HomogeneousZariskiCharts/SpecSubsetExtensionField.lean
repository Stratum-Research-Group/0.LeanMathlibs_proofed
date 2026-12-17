import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PrimeSpanOfInverse
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentPrimeElements
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u
namespace PrimesInMixedLaurentExtension

variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Field K₃] [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K₂ K₃]
  [IsScalarTower Λ K₂ K₃]

theorem le_of_spec_subset_in_extensionField {B D : Subalgebra Λ K₃} (h : spec D ⊆ spec B) : B ≤ D := fun b hb =>
  mem_of_forall_mem_spec fun R hR => by obtain ⟨q, _, rfl⟩ := h hR; exact le_localizationAt B q hb

theorem algebraMap_mem_mixedLaurentExtension (D : Subalgebra Λ K₂) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K₃) {g : K₂} (hg : g ∈ D) :
    algebraMap K₂ K₃ g ∈ mixedLaurentExtension D e₁ e₂ z :=
  Algebra.subset_adjoin (Or.inl (Or.inl (algebraMap_mem_mapToExtensionField (⟨g, hg⟩ : D))))

variable {A : Subalgebra Λ K₂} {B : Subalgebra Λ K₃} {x : A}

theorem exists_eq_mul_of_mem_other_mixedLaurentExtension (hx : (Ideal.span {x} : Ideal A).IsPrime) (hx0 : (x : K₂) ≠ 0)
    {D : Subalgebra Λ K₂} {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K₃} (hD : spec D ⊆ spec A) (hz : AlgebraicIndependent K₂ z)
    (hC : spec (mixedLaurentExtension D e₁ e₂ z) = {R | R ∈ spec B ∧ ∀ a ∈ D, algebraMap K₂ K₃ a ∈ R}) (hxD : (x : K₂)⁻¹ ∉ D)
    {D₁ : Subalgebra Λ K₂} {f₁ f₂ : ℕ} {z₁ : Fin (f₁ + f₂) → K₃} (hD₁ : spec D₁ ⊆ spec A)
    (hz₁ : AlgebraicIndependent K₂ z₁)
    (hC₁ : spec (mixedLaurentExtension D₁ f₁ f₂ z₁) = {R | R ∈ spec B ∧ ∀ a ∈ D₁, algebraMap K₂ K₃ a ∈ R})
    (hxD₁ : (x : K₂)⁻¹ ∉ D₁) {a a' : K₃} (ha : a ∈ B) (ha' : a' ∈ mixedLaurentExtension D e₁ e₂ z)
    (he : a = algebraMap K₂ K₃ x * a') : ∃ a'' ∈ mixedLaurentExtension D₁ f₁ f₂ z₁, a = algebraMap K₂ K₃ x * a'' := by
  set C := mixedLaurentExtension D e₁ e₂ z with hCdef
  set C₁ := mixedLaurentExtension D₁ f₁ f₂ z₁ with hC₁def
  have hpD := isPrime_span_of_inv_not_mem hx hx0 hD hxD
  have hpD₁ := isPrime_span_of_inv_not_mem hx hx0 hD₁ hxD₁
  have hYC : algebraMap K₂ K₃ x ∈ C := algebraMap_mem_mixedLaurentExtension D z (le_of_spec_subset hD x.2)
  have hYC₁ : algebraMap K₂ K₃ x ∈ C₁ := algebraMap_mem_mixedLaurentExtension D₁ z₁ (le_of_spec_subset hD₁ x.2)
  let YC : C := ⟨_, hYC⟩
  let YC₁ : C₁ := ⟨_, hYC₁⟩
  have h𝔮 : (Ideal.span {YC} : Ideal C).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : C) ∈ (Ideal.span {YC} : Ideal C) := by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
      have hc' : (c : K₃) * YC = 1 := by simpa using congrArg Subtype.val hc
      have := mem_span_of_eq_mul_mem_mixedLaurentExtension D hz hpD 1 c.2 (by
        show algebraMap K₂ K₃ 1 = algebraMap K₂ K₃ (x : K₂) * (c : K₃)
        rw [map_one]; exact hc'.symm.trans (mul_comm _ _))
      exact hpD.ne_top ((Ideal.eq_top_iff_one _).2 this)
    · intro a b hab
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hab
      rcases prime_algebraMap_mixedLaurentExtension D hz hpD a.2 b.2 c.2 (by
          have := congrArg Subtype.val hc; push_cast at this; rw [← this]; ring) with ⟨a', ha', e⟩ | ⟨b', hb', e⟩
      · exact Or.inl (Ideal.mem_span_singleton'.2 ⟨⟨a', ha'⟩, Subtype.ext (by push_cast; rw [e]; ring)⟩)
      · exact Or.inr (Ideal.mem_span_singleton'.2 ⟨⟨b', hb'⟩, Subtype.ext (by push_cast; rw [e]; ring)⟩)
  have hOC : localizationAt C (Ideal.span {YC}) ∈ spec C := ⟨_, h𝔮, rfl⟩
  have hOCB : localizationAt C (Ideal.span {YC}) ∈ spec B := by rw [hC] at hOC; exact hOC.1
  have hOC₁ : localizationAt C (Ideal.span {YC}) ∈ spec C₁ := by
    rw [hC₁]
    refine ⟨hOCB, fun g hg => ?_⟩
    obtain ⟨v, t, ht, hgvt⟩ := (mem_localizationAt_iff hx).1 (le_localizationAt_span_of_inv_not_mem hx hD₁ hxD₁ hg)
    let vC : C := ⟨_, algebraMap_mem_mixedLaurentExtension D z (le_of_spec_subset hD v.2)⟩
    let tC : C := ⟨_, algebraMap_mem_mixedLaurentExtension D z (le_of_spec_subset hD t.2)⟩
    have htC : tC ∉ Ideal.span {YC} := by
      intro h
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
      have hc' : (c : K₃) * YC = tC := by simpa using congrArg Subtype.val hc
      have h1 := mem_span_of_eq_mul_mem_mixedLaurentExtension D hz hpD ⟨t, le_of_spec_subset hD t.2⟩ c.2 (hc'.symm.trans (mul_comm _ _))
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h1
      apply ht
      refine mem_span_of_eq_mul_mem_localizationAt hx (le_localizationAt_span_of_inv_not_mem hx hD hxD d.2) ?_
      have := congrArg Subtype.val hd; push_cast at this; rw [← this]; ring
    refine (mem_localizationAt_iff h𝔮).2 ⟨vC, tC, htC, ?_⟩
    rw [hgvt, map_div₀]
  obtain ⟨Q, hQ, hOQ⟩ := hOC₁
  have hYQ : YC₁ ∈ Q := by
    by_contra hYQ
    have h1 := isUnitIn_localizationAt (A := C₁) hYQ
    rw [← hOQ] at h1
    exact not_isUnitIn_of_mem h𝔮 (Ideal.subset_span rfl) h1
  have ha'O : a' ∈ localizationAt C₁ Q := hOQ ▸ le_localizationAt C _ ha'
  obtain ⟨α, β, hβ, hαβ⟩ := (mem_localizationAt_iff hQ).1 ha'O
  have hβ0 := coe_ne_zero_of_not_mem hβ
  have haC₁ : a ∈ C₁ := le_of_spec_subset_in_extensionField (hC₁ ▸ fun R hR => hR.1) ha
  rcases prime_algebraMap_mixedLaurentExtension D₁ hz₁ hpD₁ haC₁ β.2 α.2 (by rw [he, hαβ]; field_simp) with h | ⟨β', hβ', e⟩
  · exact h
  · exfalso; apply hβ
    have : β = YC₁ * ⟨β', hβ'⟩ := Subtype.ext (by push_cast; exact e)
    rw [this]; exact Q.mul_mem_right _ hYQ

end PrimesInMixedLaurentExtension
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
