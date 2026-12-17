import Foliation.AllRanks.Local.Slicing.SlicePrimeIdeals
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame
import Foliation.Algebra.SerreRegularityCriterion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing

section B

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {V : Type} [Fintype V]

abbrev PowerSeriesFractionField (V : Type) (κ : Type u) [Field κ] : Type u := FractionRing (MvPowerSeries V κ)

theorem algebraMap_powerSeriesFractionField_ne_zero {b : (MvPowerSeries V κ)} (hb : b ≠ 0) : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b ≠ 0 :=
  (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb))

variable (k) in

def powerSeriesLocalization (p : Ideal (MvPowerSeries V κ)) [hp : p.IsPrime] : Subalgebra k (PowerSeriesFractionField V κ) where
  carrier := {z | ∃ a b : (MvPowerSeries V κ), b ∉ p ∧ z = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a / algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    rw [map_mul, map_mul, mul_div_mul_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * d + b * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    have hb0 : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b ≠ 0 := algebraMap_powerSeriesFractionField_ne_zero (fun h => hb (h ▸ p.zero_mem))
    have hd0 : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) d ≠ 0 := algebraMap_powerSeriesFractionField_ne_zero (fun h => hd (h ▸ p.zero_mem))
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  algebraMap_mem' c := by
    refine ⟨algebraMap k (MvPowerSeries V κ) c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), ?_⟩
    rw [map_one, div_one, ← IsScalarTower.algebraMap_apply]

variable (p : Ideal (MvPowerSeries V κ)) [hp : p.IsPrime]

theorem mem_powerSeriesLocalization {z : PowerSeriesFractionField V κ} :
    z ∈ powerSeriesLocalization k p ↔ ∃ a b : (MvPowerSeries V κ), b ∉ p ∧ z = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a / algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b := Iff.rfl

theorem algebraMap_mem_powerSeriesLocalization (a : (MvPowerSeries V κ)) : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a ∈ powerSeriesLocalization k p :=
  ⟨a, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by rw [map_one, div_one]⟩

noncomputable def toPowerSeriesLocalization : (MvPowerSeries V κ) →+* powerSeriesLocalization k p where
  toFun a := ⟨algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a, algebraMap_mem_powerSeriesLocalization p a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

noncomputable instance instAlgebraPowerSeriesLocalization : Algebra (MvPowerSeries V κ) (powerSeriesLocalization k p) := (toPowerSeriesLocalization p).toAlgebra

theorem algebraMap_powerSeriesLocalization_coe (a : (MvPowerSeries V κ)) : ((algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) a : powerSeriesLocalization k p) : PowerSeriesFractionField V κ) = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a := rfl

instance instIsScalarTowerMvPowerSeriesPowerSeriesLocalization : IsScalarTower k (MvPowerSeries V κ) (powerSeriesLocalization k p) :=
  IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    show algebraMap k (PowerSeriesFractionField V κ) c = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) (algebraMap k (MvPowerSeries V κ) c)
    exact IsScalarTower.algebraMap_apply k (MvPowerSeries V κ) (PowerSeriesFractionField V κ) c)

theorem isLocalization_powerSeriesLocalization : IsLocalization.AtPrime (powerSeriesLocalization k p) p := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : b ∉ p := hb
    have hb0 : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b ≠ 0 := algebraMap_powerSeriesFractionField_ne_zero (fun h => hb' (h ▸ p.zero_mem))
    have hinv : (algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b)⁻¹ ∈ powerSeriesLocalization k p := ⟨1, b, hb', by rw [map_one, one_div]⟩
    have h1 : (algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) b) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb0)
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  · rintro ⟨z, a, b, hb, rfl⟩
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a / algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b * algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) a
    exact div_mul_cancel₀ _ (algebraMap_powerSeriesFractionField_ne_zero (fun h => hb (h ▸ p.zero_mem)))
  · intro x y h
    refine ⟨1, ?_⟩
    have h' : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) x = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) y := congrArg Subtype.val h
    rw [IsFractionRing.injective (MvPowerSeries V κ) (PowerSeriesFractionField V κ) h']

instance instIsLocalRingPowerSeriesLocalization : IsLocalRing (powerSeriesLocalization k p) := by
  haveI := isLocalization_powerSeriesLocalization (k := k) p
  exact IsLocalization.AtPrime.isLocalRing (powerSeriesLocalization k p) p

noncomputable def powerSeriesLocalizationEquiv : Localization.AtPrime p ≃ₐ[(MvPowerSeries V κ)] powerSeriesLocalization k p := by
  haveI := isLocalization_powerSeriesLocalization (k := k) p
  exact IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (powerSeriesLocalization k p)

instance instIsRegularLocalRingPowerSeriesLocalization : IsRegularLocalRing (powerSeriesLocalization k p) := by
  haveI : IsRegularLocalRing (MvPowerSeries V κ) := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal κ V).1
  haveI : IsRegularRing (MvPowerSeries V κ) := Algebra.isRegularRing_of_isRegularLocalRing (MvPowerSeries V κ)
  exact IsRegularLocalRing.of_ringEquiv (powerSeriesLocalizationEquiv (k := k) p).toRingEquiv

instance instIsNoetherianRingPowerSeriesLocalization : IsNoetherianRing (powerSeriesLocalization k p) := inferInstance

theorem fractionRingDerivation_mem_powerSeriesLocalization (Y : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) {z : PowerSeriesFractionField V κ} (hz : z ∈ powerSeriesLocalization k p) :
    CodimOne.PowerSeries.fractionRingDerivation Y z ∈ powerSeriesLocalization k p := by
  obtain ⟨a, b, hb, rfl⟩ := hz
  have hb0 : algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) b ≠ 0 := algebraMap_powerSeriesFractionField_ne_zero (fun h => hb (h ▸ p.zero_mem))
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, CodimOne.PowerSeries.fractionRingDerivation_algebraMap,
    CodimOne.PowerSeries.fractionRingDerivation_algebraMap]
  refine ⟨b * Y a - a * Y b, b ^ 2, fun h => hb (hp.mem_of_pow_mem 2 h), ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, div_eq_mul_inv, mul_comm]
  rw [inv_pow]

noncomputable def localizedDerivation (Y : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) : Derivation k (powerSeriesLocalization k p) (powerSeriesLocalization k p) :=
  Derivation.mk'
    { toFun := fun z => ⟨CodimOne.PowerSeries.fractionRingDerivation Y z, fractionRingDerivation_mem_powerSeriesLocalization p Y z.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by simp [Derivation.leibniz]))

theorem localizedDerivation_apply (Y : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (z : powerSeriesLocalization k p) : ((localizedDerivation p Y z : powerSeriesLocalization k p) : PowerSeriesFractionField V κ) = CodimOne.PowerSeries.fractionRingDerivation Y z :=
  rfl

theorem localizedDerivation_algebraMap (Y : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (a : (MvPowerSeries V κ)) : localizedDerivation p Y (algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) a) = algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) (Y a) :=
  Subtype.ext (CodimOne.PowerSeries.fractionRingDerivation_algebraMap Y a)

theorem derivation_powerSeriesLocalization_ext {D₁ D₂ : Derivation k (powerSeriesLocalization k p) (powerSeriesLocalization k p)}
    (h : ∀ a : (MvPowerSeries V κ), D₁ (algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) a) = D₂ (algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) a)) : D₁ = D₂ := by
  haveI := isLocalization_powerSeriesLocalization (k := k) p
  have hD : ∀ a, (D₁ - D₂) (algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) a) = 0 := fun a => by
    rw [Derivation.sub_apply, h a, sub_self]
  suffices H : ∀ z, (D₁ - D₂) z = 0 by
    exact Derivation.ext fun z => by have := H z; rwa [Derivation.sub_apply, sub_eq_zero] at this
  intro z
  obtain ⟨x, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  have hb : IsUnit (algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) x.2) := IsLocalization.map_units (powerSeriesLocalization k p) x.2
  have e : IsLocalization.mk' (powerSeriesLocalization k p) x.1 x.2 * algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) x.2 =
      algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) x.1 := IsLocalization.mk'_spec _ _ _
  have h1 := congrArg (D₁ - D₂) e
  rw [Derivation.leibniz, hD, hD, smul_zero, zero_add, smul_eq_mul] at h1
  exact hb.mul_right_eq_zero.mp h1

theorem localizedDerivation_add (Y Z : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) : localizedDerivation p (Y + Z) = localizedDerivation p Y + localizedDerivation p Z :=
  derivation_powerSeriesLocalization_ext p fun a => by simp [localizedDerivation_algebraMap]

theorem localizedDerivation_smul (c : (MvPowerSeries V κ)) (Y : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) (z : powerSeriesLocalization k p) :
    localizedDerivation p (c • Y) z = algebraMap (MvPowerSeries V κ) (powerSeriesLocalization k p) c * localizedDerivation p Y z := by
  apply Subtype.ext
  rw [localizedDerivation_apply, Subalgebra.coe_mul, localizedDerivation_apply, algebraMap_powerSeriesLocalization_coe]
  have : CodimOne.PowerSeries.fractionRingDerivation (c • Y) = algebraMap (MvPowerSeries V κ) (PowerSeriesFractionField V κ) c • CodimOne.PowerSeries.fractionRingDerivation Y := by
    apply (CodimOne.PowerSeries.eq_fractionRingDerivation _ _ _).symm
    intro a
    rw [Derivation.smul_apply, CodimOne.PowerSeries.fractionRingDerivation_algebraMap, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  rw [this, Derivation.smul_apply, smul_eq_mul]

theorem localizedDerivation_lie (Y Z : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) : localizedDerivation p ⁅Y, Z⁆ = ⁅localizedDerivation p Y, localizedDerivation p Z⁆ :=
  derivation_powerSeriesLocalization_ext p fun a => by simp [localizedDerivation_algebraMap, Derivation.commutator_apply]

theorem localizedDerivation_zero : localizedDerivation p (0 : Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) = 0 := derivation_powerSeriesLocalization_ext p fun a => by simp [localizedDerivation_algebraMap]

theorem localizedDerivation_sum {ι : Type*} (s : Finset ι) (Y : ι → Derivation k (MvPowerSeries V κ) (MvPowerSeries V κ)) :
    localizedDerivation p (∑ i ∈ s, Y i) = ∑ i ∈ s, localizedDerivation p (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localizedDerivation_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, localizedDerivation_add, ih]

end B

end Foliation.AllRanks.Local.Slicing
