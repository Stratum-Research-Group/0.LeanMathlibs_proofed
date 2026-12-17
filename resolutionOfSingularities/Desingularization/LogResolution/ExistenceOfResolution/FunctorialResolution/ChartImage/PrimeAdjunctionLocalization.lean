import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.PrimeAdjunctionLocalization

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (ε : R ≃+* R')

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField : R →+* K := (R'.val : R' →+* K).comp (ε : R →+* R')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField_apply (a : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField R' ε a = ((ε a : R') : K) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField_injective : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField R' ε) := by
  intro a b h
  exact ε.injective (Subtype.val_injective h)

variable (k : R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.isUnit_ringToField (hk : k ≠ 0) : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField R' ε k) := by
  refine isUnit_iff_ne_zero.mpr ?_
  intro h
  exact hk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField_injective R' ε (by rw [h, map_zero]))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField (hk : k ≠ 0) : Localization.Away k →+* K :=
  IsLocalization.Away.lift k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.isUnit_ringToField R' ε k hk)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap (hk : k ≠ 0) (a : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk (algebraMap R (Localization.Away k) a) = ((ε a : R') : K) :=
  IsLocalization.Away.lift_eq k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.isUnit_ringToField R' ε k hk) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_invSelf (hk : k ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk (IsLocalization.Away.invSelf k) = (((ε k : R') : K))⁻¹ := by
  have h1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk) (IsLocalization.Away.mul_invSelf (S := Localization.Away k) k)
  rw [map_mul, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap] at h1
  exact (eq_inv_of_mul_eq_one_right h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_injective (hk : k ≠ 0) : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers k) z
  have hs := IsLocalization.mk'_spec (Localization.Away k) a m
  have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk) hs
  simp only at hz h2
  rw [map_mul, hz, zero_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap] at h2
  have ha : a = 0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField_injective R' ε
    rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.ringToField_apply]; exact h2.symm
  subst ha
  simp
end

end

section

section
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) (ε : R ≃+* R') (s : Finset R) (k : R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.preimageAdjoin (hk : k ≠ 0) : Subalgebra R (Localization.Away k) :=
  { (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k)).toSubring.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk) with
    algebraMap_mem' := fun a => by
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk (algebraMap R (Localization.Away k) a) ∈
        Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap]
      exact Algebra.subset_adjoin (Or.inl (ε a).2) }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_mem_adjoin (hk : k ≠ 0) (y : Localization.Away k) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk y ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k) := by
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.preimageAdjoin R' ε s k hk := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk (algebraMap R (Localization.Away k) a * IsLocalization.Away.invSelf k) ∈
      Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k)
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_invSelf]
    exact Algebra.subset_adjoin (Or.inr ⟨a, ha, by rw [div_eq_mul_inv]⟩)
  exact hle hy

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.imageChartRing (hk : k ≠ 0) : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K :=
  { ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k).toSubring.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk)) with
    algebraMap_mem' := fun r => by
      have hr : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K r ∈ R' := R'.algebraMap_mem r
      refine ⟨algebraMap R (Localization.Away k) (ε.symm ⟨_, hr⟩), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k).algebraMap_mem _, ?_⟩
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk _ = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap, RingEquiv.apply_symm_apply] }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.adjoin_le_imageChartRing (hk : k ≠ 0) :
    Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.imageChartRing R' ε s k hk := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨a, ha, rfl⟩)
  · refine ⟨algebraMap R (Localization.Away k) (ε.symm ⟨x, hx⟩), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k).algebraMap_mem _, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk _ = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap, RingEquiv.apply_symm_apply]
  · refine ⟨algebraMap R (Localization.Away k) a * IsLocalization.Away.invSelf k,
      Algebra.subset_adjoin ⟨a, ha, rfl⟩, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk _ = _
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_invSelf, div_eq_mul_inv]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.chartRingEquiv (hk : k ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k ≃+* Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k) :=
  RingEquiv.ofBijective
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField R' ε k hk).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k).val : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k →+* Localization.Away k)).codRestrict
      (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k)) (fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_mem_adjoin R' ε s k hk y.1 y.2))
    (by
      constructor
      · intro y z h
        have h' := congrArg Subtype.val h
        exact Subtype.val_injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_injective R' ε k hk h')
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.adjoin_le_imageChartRing R' ε s k hk hx
        exact ⟨⟨y, hy⟩, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.chartRingEquiv_algebraMap (hk : k ≠ 0) (a : R) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.chartRingEquiv R' ε s k hk (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k) a) : K)) = ((ε a : R') : K) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.awayToField_algebraMap R' ε k hk a
end

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.exists_prime_adjoin_localization_equiv (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.ChartImage.{u} p := by
  intro R _ _ K _ _ R' ε s k P hP hPm
  by_cases hk : k = 0
  · exfalso
    subst hk
    have : Subsingleton (Localization.Away (0 : R)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, pow_one 0⟩
    have h1 : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s (0 : R)) = 0 := Subtype.ext (Subsingleton.elim _ _)
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (h1 ▸ P.zero_mem))
  · let e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.chartRingEquiv R' ε s k hk
    refine ⟨P.comap (e.symm : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k),
      Ideal.comap_isPrime _ _, ?_, ?_⟩
    · rintro x ⟨hxR, hnu⟩ hxC
      rw [Ideal.mem_comap]
      have key : e (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k) (ε.symm ⟨x, hxR⟩)) = ⟨x, hxC⟩ := by
        apply Subtype.ext
        show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.chartRingEquiv R' ε s k hk (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k) (ε.symm ⟨x, hxR⟩)) : K)) = x
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.chartRingEquiv_algebraMap, RingEquiv.apply_symm_apply]
      have hmax : ε.symm ⟨x, hxR⟩ ∈ IsLocalRing.maximalIdeal R := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        apply hnu
        obtain ⟨b, hb⟩ := hu.exists_right_inv
        have hb' := congrArg (fun t => ((ε t : R') : K)) hb
        simp only [map_mul, RingEquiv.apply_symm_apply, map_one, MulMemClass.coe_mul,
          OneMemClass.coe_one] at hb'
        refine ⟨hxR, left_ne_zero_of_mul_eq_one hb', ?_⟩
        rw [inv_eq_of_mul_eq_one_right hb']
        exact (ε b).2
      rw [← hPm, Ideal.mem_comap] at hmax
      rw [← key]
      simpa using hmax
    · refine ⟨IsLocalization.ringEquivOfRingEquiv (M := P.primeCompl) (S := Localization.AtPrime P)
        (T := (P.comap (e.symm : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((R' : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.chartGenerators R' ε s k) →+*
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartRing s k)).primeCompl) (Q := Localization.AtPrime _) e ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        show e x ∉ Ideal.comap _ P
        rw [Ideal.mem_comap]
        simpa using hx
      · intro hy
        refine ⟨e.symm y, hy, ?_⟩
        simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.PrimeAdjunctionLocalization
