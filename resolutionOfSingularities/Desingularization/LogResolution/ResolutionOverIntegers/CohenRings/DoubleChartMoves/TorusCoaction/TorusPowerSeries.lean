import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CharacterTwistPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators



universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

namespace PowerSeriesUnitProducts

open MvPowerSeries

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.constantCoeff_prod_one_add_X_pow {N : ℕ} (e : Fin N → ℕ) :
    constantCoeff (∏ i, (1 + X i : MvPowerSeries (Fin N) ℤ) ^ e i) = ((1 : ℤˣ) : ℤ) := by
  simp [map_prod, constantCoeff_X]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.map_prod_one_add_X_pow {N : ℕ} {R : Type u} [CommRing R] (e : Fin N → ℕ) :
    map (Int.castRingHom R) (∏ i, (1 + X i : MvPowerSeries (Fin N) ℤ) ^ e i) =
      ∏ i, (1 + X i : MvPowerSeries (Fin N) R) ^ e i := by
  simp [map_prod, map_pow, map_add, map_one, map_X]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.prod_one_add_X_pow_mul_map_invOfUnit {N : ℕ} {R : Type u} [CommRing R] (e : Fin N → ℕ) :
    (∏ i, (1 + X i : MvPowerSeries (Fin N) R) ^ e i) *
      map (Int.castRingHom R) (invOfUnit (∏ i, (1 + X i : MvPowerSeries (Fin N) ℤ) ^ e i) 1) = 1 := by
  rw [← map_prod_one_add_X_pow, ← map_mul, mul_invOfUnit _ _ (constantCoeff_prod_one_add_X_pow e), map_one]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.map_intCastRingHom_eq_prod_mul_invOfUnit {N : ℕ} {R : Type u} [CommRing R] (w : Fin N → ℤ) :
    map (Int.castRingHom R) (torusCharacterSeries w) = (∏ i, (1 + X i : MvPowerSeries (Fin N) R) ^ (w i).toNat) *
      map (Int.castRingHom R) (invOfUnit (∏ i, (1 + X i : MvPowerSeries (Fin N) ℤ) ^ (-w i).toNat) 1) := by
  rw [torusCharacterSeries, map_mul, map_prod_one_add_X_pow]

end PowerSeriesUnitProducts

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.homogeneousDecompositionInInvariant : HomogeneousDecompositionInInvariant.{u} := by
  intro k K _ _ _ j G A hA f hf
  have h1 : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hA hf
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
  refine ⟨c.support, c, fun w => ⟨(hc w).2, (hc w).1⟩, ?_⟩
  rw [← hsum]
  rfl

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.torusPowerSeries : TorusPresentationEqTorusSeries.{u} := by
  intro k K _ _ _ j G tor htor
  obtain ⟨_, _, h, hτ⟩ := htor
  refine ⟨h, fun l f hf => ?_⟩
  have e := hτ l f hf
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.map_intCastRingHom_eq_prod_mul_invOfUnit]
  have hinv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.prod_one_add_X_pow_mul_map_invOfUnit (R := K) (fun i => (-l (Fin.cast h i)).toNat)
  calc tor.τ f = tor.τ f * (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin tor.N) K) ^ (-l (Fin.cast h i)).toNat) *
        MvPowerSeries.map (Int.castRingHom K) (MvPowerSeries.invOfUnit
          (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin tor.N) ℤ) ^ (-l (Fin.cast h i)).toNat) 1) := by
          rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [e, mul_assoc]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.torusPowerSeriesEval (O : Type u) [CommRing O] : EvalTorusSeriesEqCharacter O := by
  intro N ψ g hX hC w
  have h1 : ∀ i, ψ (1 + MvPowerSeries.X i) = (g i : O) := by
    intro i
    rw [map_add, map_one, hX]
    ring
  have hprod : ∀ e : Fin N → ℕ, ψ (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin N) O) ^ e i) =
      ((∏ i, g i ^ e i : Oˣ) : O) := by
    intro e
    simp [map_prod, map_pow, h1, Units.coe_prod]
  set u : Oˣ := ∏ i, g i ^ (-w i).toNat
  have hinv := congrArg ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.prod_one_add_X_pow_mul_map_invOfUnit (R := O) (fun i => (-w i).toNat))
  rw [map_mul, map_one, hprod] at hinv
  have hI : ψ (MvPowerSeries.map (Int.castRingHom O) (MvPowerSeries.invOfUnit
      (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ) ^ (-w i).toNat) 1)) = ((u⁻¹ : Oˣ) : O) := by
    calc _ = ((u⁻¹ : Oˣ) : O) * ((u : O) * ψ (MvPowerSeries.map (Int.castRingHom O) (MvPowerSeries.invOfUnit
          (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin N) ℤ) ^ (-w i).toNat) 1))) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hinv, mul_one]
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.PowerSeriesUnitProducts.map_intCastRingHom_eq_prod_mul_invOfUnit, map_mul, hprod, hI, ← Units.val_mul]
  congr 1
  simp only [u, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg, Int.toNat_sub_toNat_neg]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
