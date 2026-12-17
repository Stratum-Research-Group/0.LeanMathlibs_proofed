import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
section

open NNReal MvPowerSeries

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.exists_unit_coord_pow_eq_teichmuller_mul (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : ∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w) (i : Fin n) :
    ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord i) ^ C.α i = WittVector.teichmuller p (τ₀ i ^ C.α i) * w := by
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := hL i hi
    exact ⟨w ^ C.α i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
  · exact ⟨1, isUnit_one, by rw [C.α_zero i hi]; simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isDistinguished_chartEquation_of_isPointLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguishedSubTeichmuller V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) := by
  choose w _ he using _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.exists_unit_coord_pow_eq_teichmuller_mul C j τ₀ hL.1
  have : j (C.equation p) = (p : WittVector p O) -
      WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * ((∏ i, w i) * j C.g) := by
    have h1 : j (∏ i, C.coord i ^ C.α i) =
        ∏ i, WittVector.teichmuller p (τ₀ i ^ C.α i) * w i := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, he i]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, h1, Finset.prod_mul_distrib, map_prod]
    ring
  rw [this]; exact hD _ _ hL.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {ε : Fin n → O} (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) (i : Fin n) :
    ψ (J (C.coord i)) = j (C.coord i) + j (C.logCoordOrOne i) * WittVector.teichmuller p (ε i) := by
  rw [hG.2 i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hψ.2 i]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isPointLift_comp_powerSeriesExtension (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    {ε : Fin n → O} (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (ψ.toRingHom.comp J) τ₀ := by
  refine ⟨fun i hi => ?_, hL.2.1, hL.2.2⟩
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  refine ⟨w * (1 + WittVector.teichmuller p (ε i)),
    hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isUnit_one_add_teichmuller V hA (hψ.1 i)), ?_⟩
  show ψ (J (C.coord i)) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C j J hG ψ hψ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi, he]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (i : Fin n) :
    0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.logCoordOrOne i)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hunit, -⟩ := hN ξ hξ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hL.1 i hi
    rw [he, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_teichmuller_mul_of_isUnit hN hξ _ hw]
    have hne : τ₀ i ≠ 0 := by
      intro h0; apply hL.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)
    exact pos_iff_ne_zero.2 (fun h => hne (V.eq_zero _ h))
  · rw [map_one, hunit 1 isUnit_one]; exact zero_lt_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.exists_small_translation_of_chartDist_lt_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjective V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j j' : S →+* WittVector p O) (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)))
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1) :
    ∃ ε : Fin n → O, (∀ i, V.v (ε i) < 1) ∧
      ∀ i, j' (C.coord i) - (j (C.coord i) + j (C.logCoordOrOne i) * WittVector.teichmuller p (ε i)) ∈
        Ideal.span {j' (C.equation p)} := by
  obtain ⟨hT, hmul, -, -, -, -, hcong, hdiv, -, -, -⟩ := hN _ hξ
  have key : ∀ i, ∃ e : O, V.v e < 1 ∧
      j' (C.coord i) - (j (C.coord i) + j (C.logCoordOrOne i) * WittVector.teichmuller p e) ∈
        Ideal.span {j' (C.equation p)} := by
    intro i
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu V hN hξ C j τ₀ hL i
    have hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) < 1 :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i))) (Finset.mem_univ i)) hd
    have hlt := (div_lt_one hpos).1 hi
    obtain ⟨z, hz⟩ := hdiv _ _ hlt.le
    obtain ⟨e, he⟩ := hS _ hξ z
    refine ⟨e, ?_, ?_⟩
    · have h1 := hcong _ _ hz
      rw [hmul] at h1
      have h2 := hcong _ _ he
      rw [hT] at h2
      rw [← h2]
      by_contra hc
      rw [not_lt] at hc
      have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.logCoordOrOne i)) ≤
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) := by
        rw [h1]; exact le_mul_of_one_le_right zero_le hc
      exact absurd hlt (not_lt.2 this)
    · have : j' (C.coord i) - (j (C.coord i) + j (C.logCoordOrOne i) * WittVector.teichmuller p e) =
          (j' (C.coord i) - j (C.coord i) - j (C.logCoordOrOne i) * z) +
            j (C.logCoordOrOne i) * (z - WittVector.teichmuller p e) := by ring
      rw [this]
      exact Ideal.add_mem _ hz (Ideal.mul_mem_left _ _ he)
  choose ε hε1 hε2 using key
  exact ⟨ε, hε1, hε2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
