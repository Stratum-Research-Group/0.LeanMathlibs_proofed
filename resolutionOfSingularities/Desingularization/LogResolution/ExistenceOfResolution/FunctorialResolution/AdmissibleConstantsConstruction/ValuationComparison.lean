import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.AdmissibilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ValuationComparison
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuation_lt_of_isStrict {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hL : χ.IsStrictWithColours X L γ) (hr : 2 ≤ X.r0)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ : χ.S →+* O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C τ) : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) < Vp.v (∏ l, τ (χ.C.coord l) ^ γ l) := by
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ = (∏ l, τ (χ.C.coord l) ^ γ l) ^ X.r0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hL.2.2.2.1 i, ← pow_mul, mul_comm]
  obtain ⟨h0, h1⟩ := ht
  rw [hx, map_pow] at h1 ⊢
  set w := Vp.v (∏ l, τ (χ.C.coord l) ^ γ l)
  have hw0 : w ≠ 0 := by
    intro hw
    apply h0
    rw [hx]
    have := Vp.eq_zero _ hw
    rw [this, zero_pow (by omega)]
  have hw1 : w < 1 := by
    by_contra h
    replace h := not_lt.mp h
    exact absurd (one_le_pow₀ h : (1 : NNReal) ≤ w ^ X.r0) (not_le.mpr h1)
  exact pow_lt_self_of_lt_one₀ (pos_iff_ne_zero.mpr hw0) hw1 (by omega)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ValuationComparison
