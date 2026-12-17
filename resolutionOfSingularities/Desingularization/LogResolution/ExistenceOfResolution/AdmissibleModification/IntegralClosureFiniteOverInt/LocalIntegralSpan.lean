import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.RationalToIntegralAdjoin
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.LocalizedIntegersDvr
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.NormalizationFiniteness
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.LocalIntegralSpan
section

open Polynomial

universe u

variable {L : Type u} [Field L] [CharZero L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_of_mem_intPrimeToSubmonoid (p : ℕ) [Fact p.Prime] (s : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) : ¬ (p : ℤ) ∣ (s : ULift.{u} ℤ).down := by
  have h := s.2
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid, Submonoid.mem_comap, IsUnit.mem_submonoid_iff, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, eq_intCast] at h
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  rw [show ((ULift.ringEquiv.toRingHom (s : ULift.{u} ℤ) : ℤ) : ZMod p) = 0 from hd] at h
  exact not_isUnit_zero h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* L :=
  IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (g := (Int.castRingHom L).comp ULift.ringEquiv.toRingHom) fun s => by
      refine IsUnit.mk0 _ ?_
      simp only [RingHom.coe_comp, Function.comp_apply, eq_intCast, Int.cast_ne_zero]
      intro h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_of_mem_intPrimeToSubmonoid p s (by rw [show ULift.ringEquiv.toRingHom (s : ULift.{u} ℤ) = (s : ULift ℤ).down from rfl] at h0; rw [h0]; exact dvd_zero _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.denom_mul_localizationAtPrimeToField_mk' (p : ℕ) [Fact p.Prime] (x : ULift.{u} ℤ) (s : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) :
    (s.1.down : L) * _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField p (IsLocalization.mk' (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) x s) = (x.down : L) := by
  have h1 : ∀ y : ULift.{u} ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField p (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) y) = (y.down : L) :=
    fun y => IsLocalization.lift_eq _ y
  rw [← h1, ← h1, ← map_mul, mul_comm, IsLocalization.mk'_spec]

section

variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.prime_natCast_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_mul_of_not_dvd {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b :=
  fun h => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.prime_natCast_int p).dvd_or_dvd h).elim ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_not_dvd_mul_mem_adjoin_int [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L] (hz : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L = _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField p) (Gs : Finset L) {c : L}
    (hc : c ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Gs : Set L)) :
    ∃ e : ℤ, ¬ (p : ℤ) ∣ e ∧ (e : L) * c ∈ Algebra.adjoin ℤ (Gs : Set L) := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.prime_natCast_int p).not_dvd_one, by simpa using Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) r
    refine ⟨s.1.down, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_of_mem_intPrimeToSubmonoid p s, ?_⟩
    rw [hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.denom_mul_localizationAtPrimeToField_mk']
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨e₁, h₁, m₁⟩ := hx
    obtain ⟨e₂, h₂, m₂⟩ := hy
    refine ⟨e₁ * e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_mul_of_not_dvd p h₁ h₂, ?_⟩
    rw [show ((e₁ * e₂ : ℤ) : L) * (x + y) = (e₂ : L) * ((e₁ : L) * x) + (e₁ : L) * ((e₂ : L) * y) by
      push_cast; ring]
    exact add_mem (mul_mem (intCast_mem _ _) m₁) (mul_mem (intCast_mem _ _) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨e₁, h₁, m₁⟩ := hx
    obtain ⟨e₂, h₂, m₂⟩ := hy
    refine ⟨e₁ * e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_mul_of_not_dvd p h₁ h₂, ?_⟩
    rw [show ((e₁ * e₂ : ℤ) : L) * (x * y) = ((e₁ : L) * x) * ((e₂ : L) * y) by push_cast; ring]
    exact mul_mem m₁ m₂

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_not_dvd_isIntegral_mul [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L] (hz : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L = _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField p) (Gs : Finset L)
    {t : L} (ht : IsIntegral (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Gs : Set L)) t) :
    ∃ e : ℤ, ¬ (p : ℤ) ∣ e ∧ IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) ((e : L) * t) := by
  classical
  obtain ⟨q, hqm, hq⟩ := ht
  set P := q.map (algebraMap (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Gs : Set L)) L)
  have hcA : ∀ i, P.coeff i ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Gs : Set L) := fun i => by
    rw [coeff_map]; exact (q.coeff i).2
  choose e he hmem using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_not_dvd_mul_mem_adjoin_int p hz Gs (hcA i)
  set f := ∏ i ∈ Finset.range (P.natDegree + 1), e i
  have hf : ¬ (p : ℤ) ∣ f := by
    rw [Prime.dvd_finsetProd_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.prime_natCast_int p)]
    rintro ⟨i, -, hi⟩; exact he i hi
  refine ⟨f, hf, ?_⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_mul_of_coeff_mul_mem (Algebra.adjoin ℤ (Gs : Set L)).toSubring P (hqm.map _) ?_ (intCast_mem _ _)
    fun i => ?_
  · rw [eval_map, ← aeval_def]; exact hq
  · by_cases hi : i ∈ Finset.range (P.natDegree + 1)
    · have hfe : f = (∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, e j) * e i :=
        (Finset.prod_erase_mul _ _ hi).symm
      rw [hfe, Int.cast_mul, mul_assoc]
      exact mul_mem (intCast_mem _ _) (hmem i)
    · rw [Finset.mem_range, not_lt] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_finset_integral_span_at_prime (Gs : Finset L)
    (hF : ∀ x : L, ∃ a ∈ Algebra.adjoin ℤ (Gs : Set L), ∃ b ∈ Algebra.adjoin ℤ (Gs : Set L),
      b ≠ 0 ∧ x = a / b) :
    ∃ T : Finset L, (∀ t ∈ T, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) t) ∧
      ∀ x : L, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) x →
        ∃ e : ℤ, ¬ (p : ℤ) ∣ e ∧
          (e : L) * x ∈ Submodule.span (Algebra.adjoin ℤ (Gs : Set L)) (T : Set L) := by
  classical
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L := (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField p).toAlgebra
  have hz : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L = _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.localizationAtPrimeToField p := rfl
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_localizedIntegers.{u} p
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.isDiscreteValuationRing_localizedIntegers.{u} p
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.charZero_localizedIntegers.{u} p
  haveI : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.injective_ringHom_localizedIntegers_of_charZero p _)
  set A := Algebra.adjoin ℤ (Gs : Set L)
  set Ap := Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Gs : Set L)
  have hAAp : ∀ c ∈ A, c ∈ Ap := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap k => rw [eq_intCast]; exact intCast_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField Ap := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hAAp a ha, b, hAAp b hb, hb0, rfl⟩
  obtain ⟨-, T, hT, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_of_isDiscreteValuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (⟨Gs, rfl⟩ : Ap.FG) hfrac
  have hTi : ∀ t ∈ T, IsIntegral Ap t := by
    intro t ht
    have : t ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization Ap : Set L) := by
      rw [hN]; exact Submodule.subset_span ht
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite.mem_normalization_iff.1 this
  choose! et het hetI using fun t ht => _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_not_dvd_isIntegral_mul p hz Gs (hTi t ht)
  refine ⟨hT.toFinset.image (fun t => (et t : L) * t), ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    exact hetI t (hT.mem_toFinset.1 ht)
  · intro x hx
    have hxp : IsIntegral Ap x := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_le (S := A.toSubring) (S' := Ap.toSubring)
      (fun c hc => hAAp c hc) hx
    have hxs : x ∈ Submodule.span Ap T := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite.mem_normalization_iff.2 hxp
      rw [← SetLike.mem_coe, hN] at this
      exact this
    clear hx hxp
    induction hxs using Submodule.span_induction with
    | mem y hy =>
      exact ⟨et y, het y hy, Submodule.subset_span
        (Finset.mem_image.2 ⟨y, hT.mem_toFinset.2 hy, rfl⟩)⟩
    | zero => exact ⟨1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.prime_natCast_int p).not_dvd_one, by simp⟩
    | add y w _ _ hy hw =>
      obtain ⟨e₁, h₁, m₁⟩ := hy
      obtain ⟨e₂, h₂, m₂⟩ := hw
      refine ⟨e₁ * e₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_mul_of_not_dvd p h₁ h₂, ?_⟩
      rw [show ((e₁ * e₂ : ℤ) : L) * (y + w) = (e₂ : L) * ((e₁ : L) * y) + (e₁ : L) * ((e₂ : L) * w) by
        push_cast; ring]
      have hi : ∀ (k : ℤ) {v : L}, v ∈ Submodule.span A (↑(hT.toFinset.image
          (fun t => (et t : L) * t)) : Set L) → (k : L) * v ∈ Submodule.span A (↑(hT.toFinset.image
          (fun t => (et t : L) * t)) : Set L) := fun k v hv => by
        have := Submodule.smul_mem _ (⟨(k : L), intCast_mem _ _⟩ : A) hv
        exact this
      exact add_mem (hi _ m₁) (hi _ m₂)
    | smul c y _ hy =>
      obtain ⟨ec, hec, hcA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_not_dvd_mul_mem_adjoin_int p hz Gs c.2
      obtain ⟨ey, hey, hyA⟩ := hy
      refine ⟨ec * ey, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.not_dvd_mul_of_not_dvd p hec hey, ?_⟩
      have := Submodule.smul_mem _ (⟨_, hcA⟩ : A) hyA
      convert this using 1
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
      push_cast; ring

end

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.LocalIntegralSpan
