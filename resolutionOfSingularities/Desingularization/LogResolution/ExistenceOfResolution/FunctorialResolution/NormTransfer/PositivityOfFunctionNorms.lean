import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.PositivityOfFunctionNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.functionNorm_pos_of_adapted (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (T : Γ(V, ⊤))
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ j T) : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j T := by
  obtain ⟨⟨τ₀, hL1, hL2, -⟩, hD⟩ := hP
  obtain ⟨Tl, hTl, k, hk, r, v, hv, rfl⟩ := hA
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  obtain ⟨w, hw, hjk⟩ := hL1 k hk
  have hτ : τ₀ k ≠ 0 := by
    intro h0
    apply hL2
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [h0]
    exact zero_pow (by have := χ.C.α_pos k hk; omega)
  have hvτ : 0 < Vp.v (τ₀ k) := by
    rw [pos_iff_ne_zero]
    intro h
    exact hτ (Vp.eq_zero _ h)
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (χ.C.coord k ^ r * v)) = Vp.v (τ₀ k) ^ r := by
    rw [map_mul, map_pow, hjk, hN.2.1, mul_pow, hN.2.1]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hD (WittVector.teichmuller p (τ₀ k)) r, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hD w r]
    rw [hN.1, hN.2.2.2.2.2.2.2.2.2.1 _ hw, hN.2.2.2.2.2.2.2.2.2.1 _ (hv.map j)]
    simp
  have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (χ.C.coord k ^ r * v)) ∈
      {r | ∃ Tl : χ.S, χ.IsLiftOfSection T Tl ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl)} := ⟨_, hTl, rfl⟩
  have hb : BddAbove {r | ∃ Tl : χ.S, χ.IsLiftOfSection T Tl ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl)} :=
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hN.2.2.2.2.2.1 _⟩
  refine lt_of_lt_of_le ?_ (le_csSup hb hmem)
  rw [e]
  exact pow_pos hvτ r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.untiltIdealNorm_comap_eq_zero_iff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V B : Scheme.{u}} (ρ : V ⟶ B) (J : B.IdealSheafData) {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p}
    {j : χ.S →+* WittVector p O} {χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p} {jB : χB.S →+* WittVector p O} (hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ j χB jB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j (J.comap ρ) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χB jB J := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ J χ j χB jB hi]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.PositivityOfFunctionNorms
