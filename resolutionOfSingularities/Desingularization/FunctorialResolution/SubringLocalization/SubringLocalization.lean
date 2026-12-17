import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
universe u

section

section

variable {L : Type u} [Field L] {C : Type u} [CommRing C] (g : C →+* L) (Q : Ideal C)

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem (hg : Function.Injective g) {d : C} (hd : d ∉ Q) : g d ≠ 0 := by
  intro h
  apply hd
  have : d = 0 := hg (by rw [h, map_zero])
  rw [this]
  exact Q.zero_mem

variable [hQ : Q.IsPrime]

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.one_notMem : (1 : C) ∉ Q := (Ideal.ne_top_iff_one Q).1 hQ.ne_top

def _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (hg : Function.Injective g) : Subring L where
  carrier := {x | ∃ c d : C, d ∉ Q ∧ x = g c * (g d)⁻¹}
  mul_mem' := by
    rintro _ _ ⟨c, d, hd, rfl⟩ ⟨c', d', hd', rfl⟩
    refine ⟨c * c', d * d', fun h => (hQ.mem_or_mem h).elim hd hd', ?_⟩
    rw [map_mul, map_mul, mul_inv]; ring
  one_mem' := ⟨1, 1, _root_.Desingularization.FunctorialResolution.SubringLocalization.one_notMem Q, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, d, hd, rfl⟩ ⟨c', d', hd', rfl⟩
    refine ⟨c * d' + c' * d, d * d', fun h => (hQ.mem_or_mem h).elim hd hd', ?_⟩
    have h1 := _root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem g Q hg hd
    have h2 := _root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem g Q hg hd'
    rw [map_add, map_mul, map_mul, map_mul]
    simp only [← div_eq_mul_inv]
    rw [div_add_div _ _ h1 h2]; ring
  zero_mem' := ⟨0, 1, _root_.Desingularization.FunctorialResolution.SubringLocalization.one_notMem Q, by simp⟩
  neg_mem' := by
    rintro _ ⟨c, d, hd, rfl⟩
    exact ⟨-c, d, hd, by rw [map_neg]; ring⟩

variable (hg : Function.Injective g)

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.map_mem_localizationSubring (c : C) : g c ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg := ⟨c, 1, _root_.Desingularization.FunctorialResolution.SubringLocalization.one_notMem Q, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.inv_map_mem_localizationSubring {d : C} (hd : d ∉ Q) : (g d)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg := ⟨1, d, hd, by simp⟩

noncomputable def _root_.Desingularization.FunctorialResolution.SubringLocalization.algebraLocalizationSubring : Algebra C (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg) := (g.codRestrict (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg) (_root_.Desingularization.FunctorialResolution.SubringLocalization.map_mem_localizationSubring g Q hg)).toAlgebra

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.isLocalization_localizationSubring : @IsLocalization C _ Q.primeCompl (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg) _ (_root_.Desingularization.FunctorialResolution.SubringLocalization.algebraLocalizationSubring g Q hg) := by
  letI := _root_.Desingularization.FunctorialResolution.SubringLocalization.algebraLocalizationSubring g Q hg
  refine ⟨fun d => ?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · refine IsUnit.of_mul_eq_one (⟨(g d)⁻¹, _root_.Desingularization.FunctorialResolution.SubringLocalization.inv_map_mem_localizationSubring g Q hg d.2⟩ : _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg) (Subtype.ext ?_)
    change g d * (g d)⁻¹ = 1
    exact mul_inv_cancel₀ (_root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem g Q hg d.2)
  · obtain ⟨c, d, hd, hz⟩ := z.2
    refine ⟨(c, ⟨d, hd⟩), Subtype.ext ?_⟩
    change (z : L) * g d = g c
    rw [hz, mul_assoc, inv_mul_cancel₀ (_root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem g Q hg hd), mul_one]
  · have : g x = g y := congrArg Subtype.val h
    rw [hg this]

noncomputable def _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv : Localization.AtPrime Q ≃+* _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg :=
  letI := _root_.Desingularization.FunctorialResolution.SubringLocalization.algebraLocalizationSubring g Q hg
  haveI := _root_.Desingularization.FunctorialResolution.SubringLocalization.isLocalization_localizationSubring g Q hg
  (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg)).toRingEquiv

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.isLocalRing_localizationSubring : IsLocalRing (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg) := (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv g Q hg).isLocalRing

end

theorem _root_.Desingularization.FunctorialResolution.SubringLocalization.isUnit_subring_iff {L : Type u} [Field L] (R : Subring L) (z : R) : IsUnit z ↔ (z : L) ≠ 0 ∧ (z : L)⁻¹ ∈ R := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((w : R) : L) * ((w⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact ((w⁻¹ : Rˣ) : R).2
  · rintro ⟨h0, hi⟩
    refine IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext ?_)
    change (z : L) * (z : L)⁻¹ = 1
    exact mul_inv_cancel₀ h0

end

end Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
