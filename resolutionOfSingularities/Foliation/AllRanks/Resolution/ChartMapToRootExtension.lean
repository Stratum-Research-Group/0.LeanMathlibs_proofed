import Foliation.AllRanks.Resolution.RootExtensionNonZeroDivisor

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (F' : M) (u : ci.chartRing)

abbrev chartInputOfF : BlowupChartData M r := {ci with radicand := F'}

abbrev LocalizedRootB := Localization.Away (ci.unitRootAlgebraMap u ci.radicalInChart)

abbrev toLocalizedRootB : ci.UnitRootAlgebra u →+* LocalizedRootB ci u := algebraMap (ci.UnitRootAlgebra u) (LocalizedRootB ci u)

theorem toLocalizedRootB_injective (h : 1 ≤ ci.denominator * ci.exponent) : Function.Injective (toLocalizedRootB ci u) := by
  refine IsLocalization.injective (M := Submonoid.powers (ci.unitRootAlgebraMap u ci.radicalInChart)) (LocalizedRootB ci u) ?_
  refine Submonoid.powers_le.mpr ?_
  rw [_root_.mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => eq_zero_of_unitRootAlgebraMap_radicalInChart_mul_eq_zero ci u h x hx, fun x hx => eq_zero_of_unitRootAlgebraMap_radicalInChart_mul_eq_zero ci u h x (by rw [mul_comm]; exact hx)⟩

theorem radicalInChart_pow_mul_eq_algebraMap (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) :
    ci.radicalInChart ^ (ci.denominator * ci.exponent) * u = algebraMap M ci.chartRing F' := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  rw [hu, radicalZpow_neg_natCast, show ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical from rfl]
  rw [mul_comm, mul_assoc, ← mul_pow, radicalInv_mul_radical, one_pow, mul_one]
  rfl

abbrev algebraMapLocalizedRootB : M →+* LocalizedRootB ci u := ((toLocalizedRootB ci u).comp (ci.unitRootAlgebraMap u)).comp (algebraMap M ci.chartRing)

abbrev chartVarMulRoot : LocalizedRootB ci u := toLocalizedRootB ci u (ci.unitRootAlgebraMap u ci.radicalInChart * ci.unitRoot u)

theorem chartVarMulRoot_pow (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) :
    chartVarMulRoot ci u ^ (ci.denominator * ci.exponent) = algebraMapLocalizedRootB ci u F' := by
  rw [chartVarMulRoot, ← _root_.map_pow, mul_pow, unitRoot_pow, ← _root_.map_pow, ← _root_.map_mul, radicalInChart_pow_mul_eq_algebraMap ci F' u hu]
  rfl

theorem eval₂_poly_chartVarMulRoot (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) :
    (chartInputOfF ci F').radicalPolynomial.eval₂ (algebraMapLocalizedRootB ci u) (chartVarMulRoot ci u) = 0 := by
  rw [eval₂_poly, sub_eq_zero]
  exact chartVarMulRoot_pow ci F' u hu

def chartPolyQuotientHom (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) :
    (chartInputOfF ci F').AdjoinRadical →+* LocalizedRootB ci u := AdjoinRoot.lift _ _ (eval₂_poly_chartVarMulRoot ci F' u hu)

theorem isUnit_unitRoot (h : 1 ≤ ci.denominator * ci.exponent) : IsUnit (ci.unitRoot u) := by
  obtain ⟨tinv, ht⟩ := exists_unitRoot_mul_eq_one ci u h
  exact isUnit_iff_exists_inv.mpr ⟨tinv, ht⟩

theorem isUnit_chartVarMulRoot (h : 1 ≤ ci.denominator * ci.exponent) : IsUnit (chartVarMulRoot ci u) := by
  rw [chartVarMulRoot, _root_.map_mul]
  exact (IsLocalization.Away.algebraMap_isUnit _).mul ((isUnit_unitRoot ci u h).map _)

theorem chartPolyQuotientHom_root (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) :
    chartPolyQuotientHom ci F' u hu (AdjoinRoot.root (chartInputOfF ci F').radicalPolynomial) = chartVarMulRoot ci u := AdjoinRoot.lift_root _

def chartLocalizationHom (h : 1 ≤ ci.denominator * ci.exponent) (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ))) :
    (chartInputOfF ci F').AdjoinRadicalAway →+* LocalizedRootB ci u :=
  IsLocalization.Away.lift (S := (chartInputOfF ci F').AdjoinRadicalAway) (AdjoinRoot.root (chartInputOfF ci F').radicalPolynomial)
    (g := chartPolyQuotientHom ci F' u hu) (by rw [chartPolyQuotientHom_root]; exact isUnit_chartVarMulRoot ci u h)

section
variable (h : 1 ≤ ci.denominator * ci.exponent) (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)))

theorem chartLocalizationHom_ι (f : M) : chartLocalizationHom ci F' u h hu ((chartInputOfF ci F').toAdjoinRadicalAway f) = algebraMapLocalizedRootB ci u f := by
  unfold chartLocalizationHom
  rw [ι_eq_algebraMap, IsLocalization.Away.lift_eq]
  unfold chartPolyQuotientHom
  rw [AdjoinRoot.lift_of]

theorem chartLocalizationHom_radical : chartLocalizationHom ci F' u h hu (chartInputOfF ci F').radical = chartVarMulRoot ci u := by
  unfold chartLocalizationHom BlowupChartData.radical
  rw [IsLocalization.Away.lift_eq]
  exact chartPolyQuotientHom_root ci F' u hu

theorem chartLocalizationHom_radicalInv_mul : chartLocalizationHom ci F' u h hu (chartInputOfF ci F').radicalInv * chartVarMulRoot ci u = 1 := by
  rw [← chartLocalizationHom_radical ci F' u h hu, ← _root_.map_mul, radicalInv_mul_radical, _root_.map_one]

theorem chartLocalizationHom_generator (g : M) (n : ℕ) (hg : ci.toAdjoinRadicalAway g * ci.radicalInv ^ n ∈ ci.chartRing) (tinv : ci.UnitRootAlgebra u)
    (ht : ci.unitRoot u * tinv = 1) :
    chartLocalizationHom ci F' u h hu ((chartInputOfF ci F').toAdjoinRadicalAway g * (chartInputOfF ci F').radicalInv ^ n) =
                         toLocalizedRootB ci u (ci.unitRootAlgebraMap u ⟨_, hg⟩ * tinv ^ n) := by
  have hx := isUnit_chartVarMulRoot ci u h
  refine (hx.pow n).mul_left_injective ?_
  simp only
  rw [_root_.map_mul, _root_.map_pow, chartLocalizationHom_ι, mul_assoc, ← mul_pow, chartLocalizationHom_radicalInv_mul, one_pow, mul_one]
  rw [chartVarMulRoot, ← _root_.map_pow, ← _root_.map_mul]
  rw [show ci.unitRootAlgebraMap u ⟨_, hg⟩ * tinv ^ n * (ci.unitRootAlgebraMap u ci.radicalInChart * ci.unitRoot u) ^ n =
      ci.unitRootAlgebraMap u (⟨_, hg⟩ * ci.radicalInChart ^ n) * (ci.unitRoot u * tinv) ^ n by rw [_root_.map_mul, _root_.map_pow]; ring]
  rw [ht, one_pow, mul_one]
  have e : (⟨_, hg⟩ : ci.chartRing) * ci.radicalInChart ^ n = algebraMap M ci.chartRing g := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    rw [show ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical from rfl, mul_assoc, ← mul_pow, radicalInv_mul_radical, one_pow,
      mul_one]
    rfl
  rw [e]
  rfl

theorem chartLocalizationHom_mem_range : ∀ m ∈ (chartInputOfF ci F').chartRing, chartLocalizationHom ci F' u h hu m ∈ (toLocalizedRootB ci u).range := by
  obtain ⟨tinv, ht⟩ := exists_unitRoot_mul_eq_one ci u h
  intro m hm
  unfold BlowupChartData.chartRing at hm
  induction hm using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff.mp hy, chartLocalizationHom_radical]
      exact ⟨_, rfl⟩
    · rw [radicalZpow_neg_natCast]
      exact ⟨_, (chartLocalizationHom_generator ci F' u h hu q.1 q.2 (ι_mul_radicalInv_pow_mem_of_generator ci q.1 q.2 hq) tinv ht).symm⟩
  | algebraMap a =>
    rw [show algebraMap M (chartInputOfF ci F').AdjoinRadicalAway a = (chartInputOfF ci F').toAdjoinRadicalAway a from rfl, chartLocalizationHom_ι]
    exact ⟨_, rfl⟩
  | add x y _ _ hx hy =>
    rw [_root_.map_add]
    exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [_root_.map_mul]
    exact Subring.mul_mem _ hx hy

def rootBEquivRange : ci.UnitRootAlgebra u ≃+* (toLocalizedRootB ci u).range :=
  RingEquiv.ofBijective (toLocalizedRootB ci u).rangeRestrict
    ⟨fun a b hab => toLocalizedRootB_injective ci u h (congrArg Subtype.val hab), (toLocalizedRootB ci u).rangeRestrict_surjective⟩

def chartRingToRootB : (chartInputOfF ci F').chartRing →+* ci.UnitRootAlgebra u :=
  (rootBEquivRange ci u h).symm.toRingHom.comp
    (((chartLocalizationHom ci F' u h hu).comp (chartInputOfF ci F').chartRing.val.toRingHom).codRestrict (toLocalizedRootB ci u).range
      (fun m => chartLocalizationHom_mem_range ci F' u h hu m m.2))

theorem toLocalizedRootB_chartRingToRootB (m : (chartInputOfF ci F').chartRing) : toLocalizedRootB ci u (chartRingToRootB ci F' u h hu m) = chartLocalizationHom ci F' u h hu m := by
  have := (rootBEquivRange ci u h).apply_symm_apply
    (((chartLocalizationHom ci F' u h hu).comp (chartInputOfF ci F').chartRing.val.toRingHom).codRestrict (toLocalizedRootB ci u).range
      (fun m => chartLocalizationHom_mem_range ci F' u h hu m m.2) m)
  exact congrArg Subtype.val this

theorem unitRootAlgebraMap_algebraMap_eq_chartRingToRootB (f : M) : ci.unitRootAlgebraMap u (algebraMap M ci.chartRing f) = chartRingToRootB ci F' u h hu (algebraMap M (chartInputOfF ci F').chartRing f) := by
  apply toLocalizedRootB_injective ci u h
  rw [toLocalizedRootB_chartRingToRootB]
  exact (chartLocalizationHom_ι ci F' u h hu f).symm

theorem chartRingToRootB_radicalInChart : chartRingToRootB ci F' u h hu (chartInputOfF ci F').radicalInChart = ci.unitRootAlgebraMap u ci.radicalInChart * ci.unitRoot u := by
  apply toLocalizedRootB_injective ci u h
  rw [toLocalizedRootB_chartRingToRootB]
  exact chartLocalizationHom_radical ci F' u h hu

end

end Foliation.AllRanks.Resolution.RootExtension
