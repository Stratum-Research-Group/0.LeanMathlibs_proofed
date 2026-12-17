import Foliation.AllRanks.Resolution.DerivationUniqueOnChart

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ}

theorem chartBasis_mem (c : BlowupChartData M r) (j : Fin (c.numContacts + c.complementRank)) (i : Fin r) : c.chartBasis j i ∈ c.chartRing := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · rw [chartBasis_castAdd]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ c.radical_mem_chartRing _) (Subalgebra.algebraMap_mem _ _)
  · rw [chartBasis_natAdd]
    exact Subalgebra.algebraMap_mem _ _

def chartBasisEntry (c : BlowupChartData M r) (j : Fin (c.numContacts + c.complementRank)) (i : Fin r) : c.chartRing := ⟨c.chartBasis j i, chartBasis_mem c j i⟩

theorem chartBasisEntry_castAdd (c : BlowupChartData M r) (l : Fin c.numContacts) (i : Fin r) :
    chartBasisEntry c (Fin.castAdd c.complementRank l) i = c.radicalInChart ^ c.scaledWeight l * algebraMap M c.chartRing (c.transversalField l i) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  exact chartBasis_castAdd c l i

theorem chartBasisEntry_natAdd (c : BlowupChartData M r) (t : Fin c.complementRank) (i : Fin r) :
    chartBasisEntry c (Fin.natAdd c.numContacts t) i = algebraMap M c.chartRing (c.β t i) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_algebraMap]
  exact chartBasis_natAdd c t i

theorem span_map_chartFields_eq_span_chartBasisEntry {B : Type*} [CommRing B] (c : BlowupChartData M r) (φ : c.chartRing →+* B) :
    Submodule.span B {ζ : Fin r → B | ∃ η : Fin r → c.chartRing,
        (fun i => (η i : c.AdjoinRadicalAway)) ∈ c.chartFields ∧ ζ = fun i => φ (η i)} =
      Submodule.span B (Set.range fun j i => φ (chartBasisEntry c j i)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro ζ ⟨η, hη, rfl⟩
    obtain ⟨coef, hc⟩ := (Submodule.mem_span_range_iff_exists_fun c.chartRing).mp hη
    have hηi : ∀ i, η i = ∑ j, coef j * chartBasisEntry c j i := by
      intro i
      apply Subtype.ext
      have := congrFun hc i
      rw [Finset.sum_apply] at this
      rw [← this]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rfl
    have e : (fun i => φ (η i)) = ∑ j, φ (coef j) • (fun i => φ (chartBasisEntry c j i)) := by
      funext i
      rw [hηi, _root_.map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_mul, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨chartBasisEntry c j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

theorem span_range_eq_of_isUnit_smul {B ι : Type*} [CommRing B] (v w : ι → (Fin r → B)) (e : ι → B)
    (he : ∀ j, IsUnit (e j)) (hw : ∀ j, w j = e j • v j) :
    Submodule.span B (Set.range v) = Submodule.span B (Set.range w) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have : v j = (((he j).unit⁻¹ : Bˣ) : B) • w j := by
      rw [hw, smul_smul, (he j).val_inv_mul, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable (ci : BlowupChartData M r) (F' : M) (u : ci.chartRing)

section
variable (h : 1 ≤ ci.denominator * ci.exponent) (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)))

def rootScaleFactor (j : Fin (ci.numContacts + ci.complementRank)) : ci.UnitRootAlgebra u :=
  Fin.addCases (motive := fun _ => ci.UnitRootAlgebra u) (fun l => ci.unitRoot u ^ ci.scaledWeight l) (fun _ => 1) j

include h in
theorem isUnit_rootScaleFactor (j : Fin (ci.numContacts + ci.complementRank)) : IsUnit (rootScaleFactor ci u j) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · rw [rootScaleFactor, Fin.addCases_left]
    exact (isUnit_unitRoot ci u h).pow _
  · rw [rootScaleFactor, Fin.addCases_right]
    exact isUnit_one

theorem chartRingToRootB_chartBasisEntry (j : Fin (ci.numContacts + ci.complementRank)) (i : Fin r) :
    chartRingToRootB ci F' u h hu (chartBasisEntry (chartInputOfF ci F') j i) = rootScaleFactor ci u j * ci.unitRootAlgebraMap u (chartBasisEntry ci j i) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · rw [rootScaleFactor, Fin.addCases_left, chartBasisEntry_castAdd, chartBasisEntry_castAdd, _root_.map_mul, _root_.map_pow, chartRingToRootB_radicalInChart, ← unitRootAlgebraMap_algebraMap_eq_chartRingToRootB,
      _root_.map_mul, _root_.map_pow]
    show (ci.unitRootAlgebraMap u ci.radicalInChart * ci.unitRoot u) ^ ci.scaledWeight l * ci.unitRootAlgebraMap u (algebraMap M ci.chartRing (ci.transversalField l i)) = _
    ring
  · rw [rootScaleFactor, Fin.addCases_right, chartBasisEntry_natAdd, chartBasisEntry_natAdd, ← unitRootAlgebraMap_algebraMap_eq_chartRingToRootB, one_mul]

theorem span_map_chartFields_eq :
    Submodule.span (ci.UnitRootAlgebra u) {ζ : Fin r → ci.UnitRootAlgebra u | ∃ η : Fin r → ci.chartRing,
        (fun i => (η i : ci.AdjoinRadicalAway)) ∈ ci.chartFields ∧ ζ = fun i => (ci.unitRootAlgebraMap u) (η i)} =
      Submodule.span (ci.UnitRootAlgebra u) {ζ : Fin r → ci.UnitRootAlgebra u | ∃ η : Fin r → (chartInputOfF ci F').chartRing,
        (fun i => (η i : (chartInputOfF ci F').AdjoinRadicalAway)) ∈ (chartInputOfF ci F').chartFields ∧ ζ = fun i => chartRingToRootB ci F' u h hu (η i)} := by
  rw [span_map_chartFields_eq_span_chartBasisEntry, span_map_chartFields_eq_span_chartBasisEntry]
  refine span_range_eq_of_isUnit_smul _ _ (rootScaleFactor ci u) (isUnit_rootScaleFactor ci u h) fun j => ?_
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  exact chartRingToRootB_chartBasisEntry ci F' u h hu j i

variable (tinv : ci.UnitRootAlgebra u) (ht : ci.unitRoot u * tinv = 1)

include ht in
theorem map_R1_le (Δ : DerivationDatum M) (hR' : ∀ f ∈ Δ.ideal, f ∈ (chartInputOfF ci F').reesIdeal 1) :
    (ci.chartIdeal Δ).map (ci.unitRootAlgebraMap u) ≤ ((chartInputOfF ci F').chartIdeal Δ).map (chartRingToRootB ci F' u h hu) := by
  have hw : 1 ≤ ci.denominator := Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at h; omega)
  have hw' : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ci.denominator ≠ 0 by omega)
  rw [Ideal.map_le_iff_le_comap]
  unfold BlowupChartData.chartIdeal
  refine Ideal.span_le.mpr ?_
  rintro m ⟨f, hf, hm⟩
  have hg : ci.toAdjoinRadicalAway f * ci.radicalInv ^ ci.denominator ∈ ci.chartRing := by
    rw [← radicalZpow_neg_natCast, ← hm]; exact m.2
  have hg' : (chartInputOfF ci F').toAdjoinRadicalAway f * (chartInputOfF ci F').radicalInv ^ ci.denominator ∈ (chartInputOfF ci F').chartRing :=
    ι_mul_radicalInv_pow_mem_of_mem_Jr (chartInputOfF ci F') hw ci.denominator f (by rw [show ((ci.denominator : ℕ) : ℚ) / ((chartInputOfF ci F').denominator : ℚ) = 1 from div_self hw']; exact hR' f hf)
  have e : m = ⟨_, hg⟩ := Subtype.ext (by rw [hm, radicalZpow_neg_natCast])
  have hgen := chartRingToRootB_generator ci F' u h hu tinv ht f ci.denominator hg hg'
  have e2 : ci.unitRootAlgebraMap u ⟨_, hg⟩ = chartRingToRootB ci F' u h hu ⟨_, hg'⟩ * ci.unitRoot u ^ ci.denominator := by
    rw [hgen, mul_assoc, ← mul_pow, mul_comm tinv, ht, one_pow, mul_one]
  rw [SetLike.mem_coe, Ideal.mem_comap]
  rw [e, e2]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨f, hf, ?_⟩))
  show (chartInputOfF ci F').toAdjoinRadicalAway f * (chartInputOfF ci F').radicalInv ^ ci.denominator = (chartInputOfF ci F').toAdjoinRadicalAway f * (chartInputOfF ci F').radicalZpow (-((chartInputOfF ci F').denominator : ℤ))
  rw [radicalZpow_neg_natCast]

include ht in
theorem map_R1_ge (Δ : DerivationDatum M) (hR : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1) :
    ((chartInputOfF ci F').chartIdeal Δ).map (chartRingToRootB ci F' u h hu) ≤ (ci.chartIdeal Δ).map (ci.unitRootAlgebraMap u) := by
  have hw : 1 ≤ ci.denominator := Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at h; omega)
  have hw' : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (show ci.denominator ≠ 0 by omega)
  rw [Ideal.map_le_iff_le_comap]
  unfold BlowupChartData.chartIdeal
  refine Ideal.span_le.mpr ?_
  rintro m ⟨f, hf, hm⟩
  have hg' : (chartInputOfF ci F').toAdjoinRadicalAway f * (chartInputOfF ci F').radicalInv ^ ci.denominator ∈ (chartInputOfF ci F').chartRing := by
    rw [← radicalZpow_neg_natCast, ← hm]; exact m.2
  have hg : ci.toAdjoinRadicalAway f * ci.radicalInv ^ ci.denominator ∈ ci.chartRing :=
    ι_mul_radicalInv_pow_mem_of_mem_Jr ci hw ci.denominator f (by rw [div_self hw']; exact hR f hf)
  have e : m = ⟨_, hg'⟩ := Subtype.ext (by rw [hm, radicalZpow_neg_natCast])
  have hgen := chartRingToRootB_generator ci F' u h hu tinv ht f ci.denominator hg hg'
  rw [SetLike.mem_coe, Ideal.mem_comap]
  rw [e, hgen]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨f, hf, ?_⟩))
  show ci.toAdjoinRadicalAway f * ci.radicalInv ^ ci.denominator = ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ))
  rw [radicalZpow_neg_natCast]

end

end Foliation.AllRanks.Resolution.RootExtension
