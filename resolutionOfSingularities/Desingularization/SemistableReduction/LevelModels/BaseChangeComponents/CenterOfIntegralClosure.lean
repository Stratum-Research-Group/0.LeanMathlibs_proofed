import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.IntegralElementValuation
open scoped NNReal
namespace Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure

variable {O L : Type*} [CommRing O] [Field L] [Algebra O L] (v : Valuation L ℝ≥0)

def centerIntegralClosure (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) : Ideal (integralClosure O L) where
  carrier := {b | v (b : L) < 1}
  add_mem' := fun {a b} ha hb => v.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' := fun c b hb => by
    show v ((c : L) * (b : L)) < 1
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hb (valuation_le_one_of_isIntegral v hv c.2)

theorem mem_centerIntegralClosure_iff (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) (b : integralClosure O L) :
    b ∈ centerIntegralClosure v hv ↔ v (b : L) < 1 := Iff.rfl

theorem valuation_eq_one_of_notMem_centerIntegralClosure (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) {b : integralClosure O L}
    (hb : b ∉ centerIntegralClosure v hv) :
    v (b : L) = 1 :=
  le_antisymm (valuation_le_one_of_isIntegral v hv b.2) (not_lt.1 hb)

instance instIsPrimeCenterIntegralClosure (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) : (centerIntegralClosure v hv).IsPrime where
  ne_top' := fun h => by
    have : (1 : integralClosure O L) ∈ centerIntegralClosure v hv := h ▸ Submodule.mem_top
    rw [mem_centerIntegralClosure_iff] at this
    simp at this
  mem_or_mem' := fun {a b} hab => by
    by_contra hcon
    push Not at hcon
    rw [mem_centerIntegralClosure_iff] at hab
    have : v ((a * b : integralClosure O L) : L) = 1 := by
      show v ((a : L) * (b : L)) = 1
      rw [map_mul, valuation_eq_one_of_notMem_centerIntegralClosure v hv hcon.1, valuation_eq_one_of_notMem_centerIntegralClosure v hv hcon.2, one_mul]
    exact absurd this (ne_of_lt hab)

theorem centerIntegralClosure_isMaximal [IsLocalRing O] (hv : ∀ a : O, v (algebraMap O L a) ≤ 1)
    (hm : ∀ a : O, v (algebraMap O L a) < 1 ↔ a ∈ IsLocalRing.maximalIdeal O) :
    (centerIntegralClosure v hv).IsMaximal := by
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) (centerIntegralClosure v hv) ?_
  have : (centerIntegralClosure v hv).comap (algebraMap O (integralClosure O L)) = IsLocalRing.maximalIdeal O := by
    ext a
    exact hm a
  rw [Ideal.under, this]
  infer_instance

theorem isUnit_val_of_mem_primeCompl (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) (y : (centerIntegralClosure v hv).primeCompl) :
    IsUnit ((integralClosure O L).val.toRingHom (y : integralClosure O L)) := by
  refine IsUnit.mk0 _ fun h => ?_
  have h1 := valuation_eq_one_of_notMem_centerIntegralClosure v hv y.2
  have h2 : ((y : integralClosure O L) : L) = 0 := h
  rw [h2, map_zero] at h1
  exact zero_ne_one h1

noncomputable def localizationCenterToField (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) :
    Localization.AtPrime (centerIntegralClosure v hv) →+* L :=
  IsLocalization.lift (M := (centerIntegralClosure v hv).primeCompl) (isUnit_val_of_mem_primeCompl v hv)

theorem localizationCenterToField_algebraMap (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) (b : integralClosure O L) :
    localizationCenterToField v hv (algebraMap _ _ b) = (b : L) := IsLocalization.lift_eq _ b

theorem localizationCenterToField_injective (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) : Function.Injective (localizationCenterToField v hv) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (centerIntegralClosure v hv).primeCompl z
  rw [localizationCenterToField, IsLocalization.lift_mk'_spec, mul_zero] at hz
  have : a = 0 := Subtype.ext hz
  rw [this, IsLocalization.mk'_zero]

theorem exists_localizationCenterToField_eq_iff [IsDomain O] [IsDiscreteValuationRing O] (hinj : Function.Injective (algebraMap O L))
    (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) (halg : ∀ x : L, IsAlgebraic O x) (x : L) :
    (∃ z, localizationCenterToField v hv z = x) ↔ v x ≤ 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (centerIntegralClosure v hv).primeCompl z
    have h := (IsLocalization.lift_mk'_spec (isUnit_val_of_mem_primeCompl v hv) a
      (localizationCenterToField v hv (IsLocalization.mk' _ a s)) s).1 rfl
    have h1 : v (a : L) = v ((s : integralClosure O L) : L) * v (localizationCenterToField v hv (IsLocalization.mk' _ a s)) := by
      rw [← map_mul]; exact congrArg v h
    rw [valuation_eq_one_of_notMem_centerIntegralClosure v hv s.2, one_mul] at h1
    rw [← h1]
    exact valuation_le_one_of_isIntegral v hv a.2
  · intro hx
    obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_isAlgebraic v hinj hv (halg x) hx
    have hbM : b ∈ (centerIntegralClosure v hv).primeCompl := fun h => absurd hb (ne_of_lt h)
    refine ⟨IsLocalization.mk' _ a ⟨b, hbM⟩, ?_⟩
    rw [localizationCenterToField, IsLocalization.lift_mk'_spec]
    show (a : L) = (b : L) * x
    rw [← hab, mul_comm]

end Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure
