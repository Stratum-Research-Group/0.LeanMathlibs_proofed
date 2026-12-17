import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstancyOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.FromZerosOnLines
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ZerosOnLineBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.BallPointScaling
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.NormalizedZeros
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnitCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.UnivariateCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.PrimitiveDivisors
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.zero_exists_of_primitive_divisor (hPD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorExists.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ExistsZeroOnLineBall.{u} := by
  intro p _ O _ _ _ V hAC π₀ h g hπ ε₁ ψ₁ ψ₀ h1 h0 hlt
  set ρ := ε₁ 0 with hρdef
  have hρ1 : V.v ρ < 1 := h1.1 0
  have hρ0 : ρ ≠ 0 := by
    intro hz
    have he : ε₁ = 0 := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hz
    rw [he] at h1
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V 1 0 ψ₁ ψ₀ h1 h0
    rw [this] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨hclosed, hopen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.supEqGaussNorm V 1 π₀ ρ h g hπ hρ0 hρ1
  set G := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.gaussNorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleByTeichmuller ρ g) with hGdef
  have hrad1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε₁ ≤ V.v ρ := Finset.sup_le fun i _ => by rw [Subsingleton.elim i 0]
  have hQ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₁ g) ≤ G := hclosed.1 ⟨(ε₁, ψ₁), ⟨h1, hrad1⟩, rfl⟩
  have hG1 : G ≤ 1 := by
    refine hclosed.2 ?_
    rintro _ ⟨⟨ε, ψ⟩, ⟨hψ, _⟩, rfl⟩
    obtain ⟨-, -, -, -, -, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ ψ)
    exact hle1 _
  have hGpos : 0 < G := lt_of_le_of_lt zero_le (lt_of_lt_of_le hlt hQ1)
  obtain ⟨a, ha⟩ := V.exists_val G hGpos hG1
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at ha
    exact (ne_of_gt hGpos) ha.symm
  obtain ⟨g', k, hg', -, hdec⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaClosedBall V 1 π₀ ρ h g a hπ ha0 hρ0 hρ1
    (fun ε ψ hψ hr => by rw [ha]; exact hclosed.1 ⟨(ε, ψ), ⟨hψ, hr⟩, rfl⟩)
  have hapos : 0 < V.v a := by rw [ha]; exact hGpos
  obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_unit_coeff_of_decomposition V π₀ ρ a hπ hρ0 hapos h g g' k hg' hdec (by rw [ha]; exact hopen)
  classical
  have hex : ∃ m, IsUnit (PowerSeries.coeff m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g')) := ⟨m, hm⟩
  set n := Nat.find hex with hndef
  have hnu : IsUnit (PowerSeries.coeff n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g')) := Nat.find_spec hex
  have hlow : ∀ i < n, ¬ IsUnit (PowerSeries.coeff i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g')) := fun i hi => Nat.find_min hex hi
  have hn1 : 0 < n := by
    by_contra hn0
    have hn0' : n = 0 := by omega
    have hτ0 : V.v (0 : O) < 1 := by rw [map_zero]; exact zero_lt_one
    obtain ⟨ψ0', hψ0'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint V 1 (fun _ => 0) (fun _ => hτ0)
    have hχ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.isBallPoint_comp_scale V ρ 0 hτ0 ψ0' hψ0'
    have hε0 : (fun _ : Fin 1 => ρ * 0) = 0 := by
      funext i
      simp
    rw [hε0] at hχ
    have hψeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique V 1 0 ψ₀ _ h0 hχ
    have hval := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.norm_eq_of_decomposition V π₀ ρ a hπ h g g' k hdec ψ0'
    rw [← hψeq] at hval
    have hc0 : ψ0' g' = PowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g') := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.algHom_eq_constantCoeff (ψ0'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _).symm.toAlgHom)
        (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.comp_univariateEquiv_symm_X V 0 ψ0' hψ0', WittVector.teichmuller_zero]) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g')
      rw [AlgHom.comp_apply] at this
      change ψ0' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _).symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g')) = _ at this
      rwa [AlgEquiv.symm_apply_apply] at this
    rw [hc0] at hval
    have hunit : IsUnit (PowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.univariateEquiv _ g')) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hn0']
      exact hnu
    obtain ⟨-, -, -, -, -, -, -, -, -, hunit1, -⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.isDistinguished_apply_perturbation V π₀ h hπ ψ₀)
    rw [hunit1 _ hunit, mul_one, ha] at hval
    rw [hval] at hlt
    exact absurd (lt_of_lt_of_le hlt hQ1) (lt_irrefl _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.exists_zero_of_normalized hPD V hAC π₀ ρ a hπ h g g' k hdec n hn1 hnu hlow

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.maximal_principal_of_primitive_divisor (hPD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.DistinguishedDivisorExists.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstantOnPositiveBalls.{u} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.norm_constant_on_positive_balls_of_exists_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.zero_exists_of_primitive_divisor hPD)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootsViaWeierstrass.PrimitiveDivisors
