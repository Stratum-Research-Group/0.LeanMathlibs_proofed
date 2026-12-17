import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.Presentations

universe u

section

variable {r : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomial_add {K : Type u} [Field K] (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomial_zero {K : Type u} [Field K] (e : Fin r → Kˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (0 : Fin r → ℤ) = 1 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation (Q : AddSubmonoid (Fin r → ℤ)) {S : Type u} [CommRing S] (g : S) (m : Q → S) : Prop where
  map_add_eq_mul : ∀ a b : Q, m (a + b) = m a * m b
  map_zero_eq_one : m 0 = 1
  dvd_pow : ∀ q : Q, ∃ n : ℕ, m q ∣ g ^ n
  exists_associated : ∀ a : S, (∃ n : ℕ, a ∣ g ^ n) → ∃ q : Q, Associated a (m q)
  associated_iff : ∀ q q' : Q, Associated (m q) (m q') ↔ ∃ c d : Q, IsUnit (m c) ∧ IsUnit (m d) ∧ q + c = q' + d

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) {S : Type u} [CommRing S]
  (ι : S ≃+* R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.isUnit_iff_isUnitIn (a : S) : IsUnit a ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((ι a : R) : K) := by
  constructor
  · intro ha
    obtain ⟨w, hw⟩ := ha.map ι
    have h1 : ((w.val : R) : K) * ((w.inv : R) : K) = 1 := by
      exact congrArg Subtype.val w.mul_inv
    rw [← hw]
    refine ⟨w.val.2, ?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]
      exact w.inv.2
  · rintro ⟨-, hne, hinv⟩
    refine IsUnit.of_mul_eq_one (ι.symm ⟨_, hinv⟩) (ι.injective ?_)
    apply Subtype.ext
    simp [mul_inv_cancel₀ hne]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.dvd_pow_iff_exists_mul (g : S) (f' : K) (hg : ((ι g : R) : K) = f') (a : S) (n : ℕ) :
    a ∣ g ^ n ↔ ∃ h ∈ R, f' ^ n = ((ι a : R) : K) * h := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(ι c : K), (ι c).2, ?_⟩
    have := congrArg (fun z => ((ι z : R) : K)) hc
    simpa [hg] using this
  · rintro ⟨h, hh, he⟩
    refine ⟨ι.symm ⟨h, hh⟩, ι.injective ?_⟩
    apply Subtype.ext
    simp [hg, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.associated_iff_unit_mul (x y : S) :
    Associated x y ↔ ∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ ((ι x : R) : K) = w * ((ι y : R) : K) := by
  constructor
  · intro hxy
    obtain ⟨U, hU⟩ := hxy.symm
    refine ⟨((ι U : R) : K), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.isUnit_iff_isUnitIn R ι _).1 U.isUnit, ?_⟩
    rw [← hU]
    simp [mul_comm]
  · rintro ⟨w, hw, he⟩
    have hu : IsUnit (ι.symm ⟨w, hw.1⟩) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.isUnit_iff_isUnitIn R ι]
      simpa using hw
    obtain ⟨U, hU⟩ := hu
    refine Associated.symm ⟨U, ι.injective ?_⟩
    apply Subtype.ext
    rw [hU]
    simp [he, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.divisorMonoidPresentation_of_chart {Q : AddSubmonoid (Fin r → ℤ)} (e : Fin r → Kˣ) (f' : K) (g : S) (hg : ((ι g : R) : K) = f')
    (m : Q → S) (hm : ∀ q : Q, ((ι (m q) : R) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)
    (h1 : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R ∧ ∃ (n : ℕ), ∃ h ∈ R, f' ^ n = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h)
    (h2 : ∀ m ∈ R, (∃ (n : ℕ), ∃ h ∈ R, f' ^ n = m * h) → ∃ q ∈ Q, ∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ m = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q)
    (h3 : ∀ q ∈ Q, ∀ q' ∈ Q, (∃ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q = w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q') ↔
        ∃ c ∈ Q, ∃ d ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d) ∧ q + c = q' + d) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.DivisorMonoidPresentation Q g m := by
  have hU : ∀ c : Q, IsUnit (m c) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c) := fun c => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.isUnit_iff_isUnitIn R ι, hm]
  refine ⟨fun a b => ι.injective (Subtype.ext ?_), ι.injective (Subtype.ext ?_), fun q => ?_, fun a ha => ?_,
    fun q q' => ?_⟩
  · simp [hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomial_add]
  · simp [hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.monomial_zero]
  · obtain ⟨-, n, h, hh, he⟩ := h1 q q.2
    exact ⟨n, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.dvd_pow_iff_exists_mul R ι g f' hg _ n).2 ⟨h, hh, by rw [hm]; exact he⟩⟩
  · obtain ⟨n, hn⟩ := ha
    obtain ⟨h, hh, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.dvd_pow_iff_exists_mul R ι g f' hg a n).1 hn
    obtain ⟨q, hq, w, hw, hmq⟩ := h2 _ (ι a).2 ⟨n, h, hh, he⟩
    refine ⟨⟨q, hq⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.associated_iff_unit_mul R ι _ _).2 ⟨w, hw, ?_⟩⟩
    rw [hm]
    exact hmq
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.associated_iff_unit_mul R ι, hm, hm, h3 q q.2 q' q'.2]
    constructor
    · rintro ⟨c, hc, d, hd, hcu, hdu, he⟩
      exact ⟨⟨c, hc⟩, ⟨d, hd⟩, (hU _).2 hcu, (hU _).2 hdu, Subtype.ext (by simpa using he)⟩
    · rintro ⟨c, d, hcu, hdu, he⟩
      exact ⟨c, c.2, d, d.2, (hU c).1 hcu, (hU d).1 hdu, by simpa using congrArg Subtype.val he⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RuleIdealLocalGeneration.Presentations
