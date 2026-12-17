import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.ChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.SaturatedFreeCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularChartsOfMinimum
universe u

section

open Algebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.piecewiseFunction_nonneg {M : Type u} [CommMonoid M] {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ)
    (N : ℕ) (u : M →* Multiplicative ℕ) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u := by
  have hOK : B.IsAdmissible := hH.2.1.1
  have hloc := hOK.2.2.2.2.2.1 u
  have hpos : (B.locate u).2 ∈ (B.cone (B.locate u).1).positiveOrthant := hloc.2.1.2
  have hψ := (hH.2.2.2 (B.cone (B.locate u).1) ⟨_, hloc.1, rfl⟩).2.1 _ hpos
  have hβ : 0 ≤ B.correction N u := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hpos.2 j)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction
  push_cast
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.piecewiseFunction_scale {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (N D : ℕ)
    (u : M →* Multiplicative ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N D u = (D : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction; push_cast; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isGoodMinimum_of_minimum {M : Type u} [CommMonoid M] {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ) {N d n : ℕ}
    {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))}
    {V : Finset (GrothendieckGroup M)} (hE : ∀ p ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2)
    (hle : ∀ u, ∀ w ∈ V, (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ))
    (hex : ∀ u, ∃ w ∈ V, (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ))
    (hdom : ∀ w ∈ V, ∃ p ∈ E, ∀ u, ((d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ) ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i))) :
    ∃ μ : (M →* Multiplicative ℕ) → ℤ, (∀ u, ((μ u : ℤ) : ℚ) = (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ := by
  let μ : (M →* Multiplicative ℕ) → ℤ := fun u => ⌊(d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u⌋
  have hμ : ∀ u, ((μ u : ℤ) : ℚ) = (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u := by
    intro u
    obtain ⟨w, _, hw⟩ := hex u
    simp only [μ, hw, Int.floor_intCast]
  refine ⟨μ, hμ, hE, fun u w hw => ?_, fun u => ?_, fun w hw => ?_, fun u => ?_⟩
  · have := hle u w hw; rw [← hμ] at this; exact_mod_cast this
  · obtain ⟨w, hw, h⟩ := hex u; rw [← hμ] at h; exact ⟨w, hw, by exact_mod_cast h⟩
  · obtain ⟨p, hp, h⟩ := hdom w hw
    refine ⟨p, hp, fun u => ?_⟩
    rw [← h u, ← hμ]; exact_mod_cast Iff.rfl
  · have : (0 : ℚ) ≤ (μ u : ℚ) := by rw [hμ]; exact mul_nonneg (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.piecewiseFunction_nonneg hH N u)
    exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.unimodularCharts_of_unimodularMinimum (hUni : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularMinimumProperty.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallySaturatedFreeCharts.{u} := by
  intro M _ B ψ hH
  obtain ⟨N₀, d, n, E, hd, hE, hN⟩ := hUni M B ψ hH
  refine ⟨N₀, d * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E + 1), by positivity, fun N hN₀ j hj => ?_⟩
  obtain ⟨V, hle, hex, hdom⟩ := hN N hN₀
  obtain ⟨μ, hμ, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.isGoodMinimum_of_minimum hH hE hle hex hdom
  have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E < j * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E + 1) := by nlinarith
  have hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N (j * (d * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E + 1)))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ (j * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E + 1)) := by
    ext m
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet, Set.mem_ofPred_eq]
    refine forall_congr' fun u => ?_
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N (j * (d * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E + 1))) u = (((j * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E + 1) : ℕ) : ℤ) * μ u : ℤ) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.piecewiseFunction_scale]; push_cast; rw [hμ]; ring
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction, h1, Int.floor_intCast, Int.toNat_le]
  intro k hk
  rw [hK] at hk ⊢
  exact hG.chart_saturated_and_free hH.1 hq k hk

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularChartsOfMinimum
