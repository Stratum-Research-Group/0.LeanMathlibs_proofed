import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.DistinguishedImage
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.LogFactorDecomposition
section

open NNReal

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_mul_pow_eq_of_mem_adjoin {k L : Type u} [CommRing k] [Field L] [Algebra k L] {T : Type u} [CommRing T] (θ : T →+* L)
    (hk : ∀ c : k, ∃ x, θ x = algebraMap k L c) {r : ℕ} (s0 : T) (num : Fin r → T) (gen : Fin r → L)
    (hnum : ∀ i, gen i * θ s0 = θ (num i)) {y : L} (hy : y ∈ Algebra.adjoin k (Set.range gen)) :
    ∃ (d : ℕ) (a : T), y * θ s0 ^ d = θ a := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, num i, by rw [pow_one, hnum]⟩
  | algebraMap c =>
    obtain ⟨x, hx⟩ := hk c
    exact ⟨0, x, by rw [pow_zero, mul_one, hx]⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, a₁, h₁⟩ := hx
    obtain ⟨d₂, a₂, h₂⟩ := hy
    refine ⟨d₁ + d₂, a₁ * s0 ^ d₂ + a₂ * s0 ^ d₁, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, a₁, h₁⟩ := hx
    obtain ⟨d₂, a₂, h₂⟩ := hy
    refine ⟨d₁ + d₂, a₁ * a₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    ring

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_mk_coord_eq_add_logFactor_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n n' : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S')
    (j' : S' →+* WittVector p O) (τ' : Fin n' → O) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (κ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}))
    (hπ : Vp.v π₀ < 1) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C' j' τ')
    (hsp : Ideal.span {j' (C'.equation p)} = Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})
    (hFF : κ (C'.equation p) = 0)
    (hcc : ∀ s, ∃ g, Ideal.Quotient.mk _ g = κ s ∧ MvPowerSeries.constantCoeff g = j' s)
    (hbd : ∀ i ∈ C'.xs, ∀ (ε : Fin n → O) ψ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = κ (C'.coord i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) ≤ Vp.v (τ' i)) :
    ∀ i, ∃ g, Ideal.Quotient.mk _ (MvPowerSeries.C (j' (C'.coord i)) + MvPowerSeries.C (j' (C'.logCoordOrOne i)) * g) =
      κ (C'.coord i) ∧ MvPowerSeries.constantCoeff g = 0 := by
  obtain ⟨⟨J', hJ'⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n' S' C' j'
  have hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller (fun _ : Fin n => (1 : O)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller
    rw [show (fun _ : Fin n => WittVector.teichmuller p (1 : O)) = 1 from funext fun _ => map_one _,
      MvPowerSeries.rescale_one]
    rfl
  have hI : Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h} = Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller (fun _ : Fin n => (1 : O)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} := by
    rw [hs]
  let e := Ideal.quotEquivOfEq hI
  have he : ∀ g s, Ideal.Quotient.mk _ g = e (κ s) → Ideal.Quotient.mk _ g = κ s := fun g s hg => by
    have := congrArg e.symm hg
    rwa [RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk] at this
  have hcc' : ∀ (s : S') (g : MvPowerSeries (Fin n) (WittVector p O)),
      Ideal.Quotient.mk _ g = (e.toRingHom.comp κ) s →
      MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} := by
    intro s g hg
    obtain ⟨g0, hg0, hc0⟩ := hcc s
    replace hg := he g s hg
    rw [← hg0] at hg
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hg)
    have := congrArg MvPowerSeries.constantCoeff hc
    rw [map_mul, map_sub, hc0] at this
    rw [← this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hbd' : ∀ i ∈ C'.xs, ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O]
      WittVector p O) (g : MvPowerSeries (Fin n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
      Ideal.Quotient.mk _ g = (e.toRingHom.comp κ) (C'.coord i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller (fun _ => 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ Vp.v (τ' i) := by
    intro i hi ε ψ g hψ hg
    have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.isDistinguished_map_distinguishedPowerSeries Vp π₀ h hπ ψ
    replace hg := he g _ hg
    rw [hs]
    obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_sub_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd _ _).trans (max_le (hbd i hi ε ψ g hψ hg) ?_)
    obtain ⟨w, hw, hjw⟩ := hL.1 i hi
    rw [hjw, hmul, hT, hunit w hw, mul_one]
  obtain ⟨Θ, hΘ0, hΘ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsPowerSeriesLiftOfQuotientMap Vp n n' S' C' j' τ' J' π₀ (fun _ => 1) h (e.toRingHom.comp κ) hπ hL
    hJ' hsp (by simp [hFF]) hcc' hbd'
  intro i
  refine ⟨Θ i, ?_, hΘ0 i⟩
  rw [← he _ _ (hΘ (C'.coord i))]
  have hsub : MvPowerSeries.HasSubst Θ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΘ0
  refine congrArg (Ideal.Quotient.mk _) ?_
  rw [hJ'.2 i, ← MvPowerSeries.substAlgHom_apply hsub, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
    MvPowerSeries.substAlgHom_X, MvPowerSeries.c_eq_algebraMap]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.LogFactorDecomposition
