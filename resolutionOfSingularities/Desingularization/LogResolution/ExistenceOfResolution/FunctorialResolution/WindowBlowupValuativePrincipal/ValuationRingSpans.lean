import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.ValuationRingSpans
universe u

section

section
variable {B : Type u} [CommRing B] [IsDomain B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.mem_range_of_forall_valuationSubring [IsIntegrallyClosed B] (x : FractionRing B)
    (hx : ∀ V : ValuationSubring (FractionRing B), (∀ b : B, algebraMap B (FractionRing B) b ∈ V) → x ∈ V) :
    ∃ b : B, algebraMap B (FractionRing B) b = x := by
  let T : Subring (FractionRing B) := (algebraMap B (FractionRing B)).range
  have : IsIntegrallyClosedIn T (FractionRing B) := by
    rw [Subring.isIntegrallyClosedIn_iff]
    intro y hy
    let _ : Algebra B T := (algebraMap B (FractionRing B)).rangeRestrict.toAlgebra
    have : IsScalarTower B T (FractionRing B) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral B T :=
      Algebra.IsIntegral.of_surjective (Algebra.ofId B T) (algebraMap B (FractionRing B)).rangeRestrict_surjective
    have hyB : IsIntegral B y := isIntegral_trans y hy
    obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing B)).mp hyB
    exact ⟨b, hb⟩
  by_contra hxT
  have hxT' : x ∉ T := fun ⟨b, hb⟩ => hxT ⟨b, hb⟩
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxT'
  exact hxV (hx V (fun b => hV ⟨b, rfl⟩))

end

section
variable {B : Type u} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsLocalRing B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.eq_span_of_forall_valuationRing (J : Ideal B) (h : B) (h0 : h ≠ 0)
    (hv : ∀ (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (φ : B →+* R),
      J.map φ = (Ideal.span {h}).map φ) :
    J = Ideal.span {h} := by
  have hinj := IsFractionRing.injective B (FractionRing B)
  have hh0 : algebraMap B (FractionRing B) h ≠ 0 := fun e => h0 (hinj (by rw [e, map_zero]))
  have hle : J ≤ Ideal.span {h} := by
    intro f hf
    have hx : ∀ V : ValuationSubring (FractionRing B), (∀ b : B, algebraMap B (FractionRing B) b ∈ V) →
        algebraMap B (FractionRing B) f / algebraMap B (FractionRing B) h ∈ V := by
      intro V hV
      let φ : B →+* V := (algebraMap B (FractionRing B)).codRestrict V hV
      have hmem : φ f ∈ (Ideal.span {h}).map φ := by rw [← hv V φ]; exact Ideal.mem_map_of_mem φ hf
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc' : (c : FractionRing B) * algebraMap B (FractionRing B) h = algebraMap B (FractionRing B) f := by
        have := congrArg Subtype.val hc
        simpa [φ] using this
      rw [← hc', mul_div_assoc, div_self hh0, mul_one]
      exact c.2
    obtain ⟨b, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.mem_range_of_forall_valuationSubring _ hx
    rw [Ideal.mem_span_singleton']
    refine ⟨b, hinj ?_⟩
    rw [map_mul, hb, div_mul_cancel₀ _ hh0]
  refine le_antisymm hle ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  by_contra hhJ
  have hJm : J ≤ Ideal.span {h} * IsLocalRing.maximalIdeal B := by
    intro f hf
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hle hf)
    rw [Ideal.mem_span_singleton_mul]
    refine ⟨b, ?_, by rw [← hb, mul_comm]⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hhJ
    have e : h = f * ↑hu.unit⁻¹ := by
      rw [← hb, mul_comm b h, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [e]
    exact J.mul_mem_right _ hf
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap B (FractionRing B))
  have : ValuationRing V.toSubring := inferInstanceAs (ValuationRing V)
  have hmem : (algebraMap B (FractionRing B)).codRestrict V.toSubring hV h ∈
      J.map ((algebraMap B (FractionRing B)).codRestrict V.toSubring hV) := by
    rw [hv V.toSubring]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self h)
  have hmem2 := Ideal.map_mono hJm hmem
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_mul] at hmem2
  obtain ⟨y, hy, hyeq⟩ := hmem2
  have : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  have hmax : Ideal.map ((algebraMap B (FractionRing B)).codRestrict V.toSubring hV) (IsLocalRing.maximalIdeal B) ≤
      IsLocalRing.maximalIdeal V.toSubring := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal b).mp hb (hloc.map_nonunit b hu)
  have hyn : ¬ IsUnit y := (IsLocalRing.mem_maximalIdeal y).mp (hmax hy)
  have hφh : (algebraMap B (FractionRing B)).codRestrict V.toSubring hV h ≠ 0 := by
    intro e
    apply hh0
    have := congrArg Subtype.val e
    simpa using this
  have hy1 : y = 1 := mul_left_cancel₀ hφh (by rw [hyeq, mul_one])
  exact hyn (hy1 ▸ isUnit_one)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.eq_span_of_valuative {A : Type u} [CommRing A]
    (hA : ∀ (P : Ideal A) [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (I : Ideal A) (g : A) (hg : g ∈ nonZeroDivisors A)
    (hv : ∀ (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (φ : A →+* R),
      I.map φ = (Ideal.span {g}).map φ) :
    I = Ideal.span {g} := by
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have hd := (hA P).1
  have hic := (hA P).2
  rw [Ideal.map_span, Set.image_singleton]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.eq_span_of_forall_valuationRing (B := Localization.AtPrime P)
  · intro e
    rw [IsLocalization.map_eq_zero_iff P.primeCompl] at e
    obtain ⟨m, hm⟩ := e
    have hm0 : (m : A) = 0 := (mem_nonZeroDivisors_iff.mp hg).1 _ (by rw [mul_comm]; exact hm)
    exact m.2 (hm0 ▸ P.zero_mem)
  · intro R _ _ _ φ
    have := hv R (φ.comp (algebraMap A (Localization.AtPrime P)))
    rw [← Ideal.map_map, ← Ideal.map_map, Ideal.map_span, Set.image_singleton] at this
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.ValuationRingSpans
