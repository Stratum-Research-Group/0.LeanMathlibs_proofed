import Foliation.AllRanks.Resolution.RootExtensionSpanAndIdeal
namespace Foliation.AllRanks.Resolution end Foliation.AllRanks.Resolution

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

lemma _root_.Foliation.AllRanks.Resolution.der_apply_add {A : Type*} [CommRing A] (D : IntDerivation A) (a b : A) : D (a + b) = D a + D b :=
  _root_.map_add D a b

variable {M : Type u} [CommRing M] {r : ℕ}

theorem _root_.Foliation.AllRanks.Resolution.isChartDatum_der_algebraMap_eq_sum_chartBasisEntry (Δ : DerivationDatum M) (hr : Δ.rank = r) (c : BlowupChartData M r) (Dt : Fin r → IntDerivation c.AdjoinRadicalAway)
    (hE : c.IsActionExtension Δ hr Dt) (D1 : DerivationDatum c.chartRing) (hC : c.IsChartDatum Δ hr Dt D1)
    (h : D1.rank = c.numContacts + c.complementRank) (i : Fin (c.numContacts + c.complementRank)) (f : M) :
    D1.derivation (Fin.cast h.symm i) (algebraMap M c.chartRing f) =
      ∑ k, chartBasisEntry c i k * algebraMap M c.chartRing (Δ.derivation (Fin.cast hr.symm k) f) := by
  obtain ⟨h0, hD, -, -⟩ := hC
  apply Subtype.ext
  rw [hD, AddSubmonoidClass.coe_finsetSum]
  have e : Fin.cast h0 (Fin.cast h.symm i) = i := Fin.ext rfl
  rw [e]
  unfold BlowupChartData.actionLocal
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hE (Fin.cast hr.symm k) f
  rw [show Fin.cast hr (Fin.cast hr.symm k) = k from Fin.ext rfl] at hk
  show c.chartBasis i k * Dt k (c.toAdjoinRadicalAway f) = c.chartBasis i k * c.toAdjoinRadicalAway (Δ.derivation (Fin.cast hr.symm k) f)
  rw [hk]

variable (ci : BlowupChartData M r) (F' : M) (u : ci.chartRing)

section
variable (h : 1 ≤ ci.denominator * ci.exponent) (hu : (u : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway F' * ci.radicalZpow (-((ci.denominator * ci.exponent : ℕ) : ℤ)))
  (hn : IsUnit ((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u))

theorem _root_.Foliation.AllRanks.Resolution.chartRingToRootB_radicalInChart_mul_eq_zero_imp : ∀ b : ci.UnitRootAlgebra u, chartRingToRootB ci F' u h hu (chartInputOfF ci F').radicalInChart * b = 0 → b = 0 := by
  intro b hb
  rw [chartRingToRootB_radicalInChart, mul_assoc] at hb
  have h1 := eq_zero_of_unitRootAlgebraMap_radicalInChart_mul_eq_zero ci u h _ hb
  exact ((isUnit_unitRoot ci u h).mul_right_eq_zero).mp h1

theorem _root_.Foliation.AllRanks.Resolution.chartRingToRootB_chartDatum_der_eq_fac_mul_extendDerRootB (Δ : DerivationDatum M) (hr : Δ.rank = r) (Dt : Fin r → IntDerivation ci.AdjoinRadicalAway)
    (Dt' : Fin r → IntDerivation (chartInputOfF ci F').AdjoinRadicalAway) (hE : ci.IsActionExtension Δ hr Dt) (hE' : (chartInputOfF ci F').IsActionExtension Δ hr Dt')
    (D1 : DerivationDatum ci.chartRing) (D1' : DerivationDatum (chartInputOfF ci F').chartRing) (hC : ci.IsChartDatum Δ hr Dt D1)
    (hC' : (chartInputOfF ci F').IsChartDatum Δ hr Dt' D1') (hh : D1.rank = ci.numContacts + ci.complementRank)
    (hh' : D1'.rank = ci.numContacts + ci.complementRank) (i : Fin (ci.numContacts + ci.complementRank)) :
    ∀ m', chartRingToRootB ci F' u h hu (D1'.derivation (Fin.cast hh'.symm i) m') =
      rootScaleFactor ci u i * extendDerRootB ci u hn h (D1.derivation (Fin.cast hh.symm i)) (chartRingToRootB ci F' u h hu m') := by
  refine ext_of_leibniz_of_algebraMap (chartInputOfF ci F') (chartRingToRootB ci F' u h hu) _ _ ?_ ?_ ?_ ?_ ?_ hn h (chartRingToRootB_radicalInChart_mul_eq_zero_imp ci F' u h hu)
  · intro x y
    rw [der_apply_add, _root_.map_add]
  · intro x y
    rw [BlowupChartRing.der_mul, _root_.map_add, _root_.map_mul, _root_.map_mul]
  · intro x y
    rw [_root_.map_add, der_apply_add, mul_add]
  · intro x y
    rw [_root_.map_mul, BlowupChartRing.der_mul]
    ring
  · intro f
    rw [← unitRootAlgebraMap_algebraMap_eq_chartRingToRootB, extendDerRootB_unitRootAlgebraMap, isChartDatum_der_algebraMap_eq_sum_chartBasisEntry Δ hr (chartInputOfF ci F') Dt' hE' D1' hC' hh' i f,
      isChartDatum_der_algebraMap_eq_sum_chartBasisEntry Δ hr ci Dt hE D1 hC hh i f, _root_.map_sum, _root_.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.map_mul, _root_.map_mul, chartRingToRootB_chartBasisEntry, ← unitRootAlgebraMap_algebraMap_eq_chartRingToRootB, mul_assoc]

end

theorem _root_.Foliation.AllRanks.Resolution.kummerChart_independent_of_equation' : AnyUniverse.BlowupChartsCommonRootExtension.{u} := by
  intro M _ Δ r hr ci v F' hH hH' u hu q1 hq huq
  obtain ⟨hD, hw, hN, -, -, -, -, -, -, -, -, -, hR, -⟩ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hR', -⟩ := hH'
  have h : 1 ≤ ci.denominator * ci.exponent := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨tinv, ht⟩ := exists_unitRoot_mul_eq_one ci u h
  have hn : IsUnit ((ci.denominator * ci.exponent : ℕ) : ci.UnitRootAlgebra u) := by
    have := (hD.2.1 (ci.denominator * ci.exponent) (by omega)).map ((ci.unitRootAlgebraMap u).comp (algebraMap M ci.chartRing))
    rwa [_root_.map_natCast] at this
  refine ⟨chartRingToRootB ci F' u h hu, tinv, exists_isPrime_comap_unitRootAlgebraMap_eq ci u h q1 hq huq, ht, unitRoot_pow ci u,
    unitRootAlgebraMap_algebraMap_eq_chartRingToRootB ci F' u h hu, chartRingToRootB_radicalInChart ci F' u h hu, closure_range_unitRootAlgebraMap_eq ci F' u h hu tinv ht,
    span_map_chartFields_eq ci F' u h hu,
    le_antisymm (map_R1_le ci F' u h hu tinv ht Δ hR') (map_R1_ge ci F' u h hu tinv ht Δ hR), ?_⟩
  intro Dt Dt' hE hE' D1 D1' hC hC' hh hh'
  refine ⟨fun i => extendDerRootB ci u hn h (D1.derivation (Fin.cast hh.symm i)), fun i => ⟨fun m => extendDerRootB_unitRootAlgebraMap ci u hn h _ m, ?_⟩⟩
  exact chartRingToRootB_chartDatum_der_eq_fac_mul_extendDerRootB ci F' u h hu hn Δ hr Dt Dt' hE hE' D1 D1' hC hC' hh hh' i

end Foliation.AllRanks.Resolution.RootExtension

namespace Foliation.AllRanks.Resolution

theorem kummerChart_independent_of_equation : AnyUniverse.BlowupChartsCommonRootExtension.{u} := kummerChart_independent_of_equation'

end Foliation.AllRanks.Resolution
