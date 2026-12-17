import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.AffineIdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.MinorIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.PrincipalMinorSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.PullbackStalkIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.ValuativePrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrictTransforms.FromPrincipalDifference
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.saturated_end_data_of_generated_by_minor (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsGeneratedByMinor.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsJacobianChartDataEnd.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.ExistsSaturatedTransverseParameters.{u} p := by
  intro Tr κ Er U hH hK x hx hz
  obtain ⟨U0, χ, M, AA, gv, τ, Tl, g, hx1, hAA, hτ, hgv, hDiff⟩ := hD Tr κ Er U hH hK x hx hz
  obtain ⟨f0, J, hf, hJ, hjac, hnnn⟩ := hP Tr κ Er U hH hK x hx hz U0 χ M AA gv τ Tl g hx1 hAA hτ hgv
  have hent : ∀ i, ∃ e : (U.T2.level κ.L').2.V.presheaf.stalk x,
      e * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ ^ κ.N * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx1 AA).submatrix f0 J).det) =
      Matrix.mulVec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx1 AA).submatrix f0 J).adjugate
        (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 (gv (f0 a))) i := by
    intro i
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.adjugate_mulVec_mem_minorIdeal (Er.c - 1) κ.h κ.N (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx1 AA)
      (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 (gv a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ) f0 J hf hJ i
    rw [hnnn] at hm
    exact Ideal.mem_span_singleton'.1 hm
  choose e he using hent
  have hE := hDiff f0 J hf hJ hjac hnnn e (fun i => (mul_comm _ _).trans (he i))
  have hc : Er.c - 1 + 1 = Er.c := by have := Er.c_pos; omega
  refine ⟨fun i => e (Fin.cast hc.symm i), ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ ^ κ.N *
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx1 AA).submatrix f0 J).det, fun i => ?_, Er.r0 * (κ.N + κ.h + 1), ?_⟩, ?_⟩
  · rw [mul_comm, he]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkIdeal _ x) fun k _ => Ideal.mul_mem_left _ _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.mem_stalkIdeal_iff _ x).2 (hgv _))
  · have hτm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ ^ (κ.h + 1) ∈
        Ideal.span {((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx1 AA).submatrix f0 J).det} := by
      rw [← hjac]
      exact Ideal.subset_span (Set.mem_insert _ _)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hτm
    have hpow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ ^ (κ.N + κ.h + 1) ∈ Ideal.span
        {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ ^ κ.N * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx1 AA).submatrix f0 J).det} := by
      refine Ideal.mem_span_singleton'.2 ⟨d, ?_⟩
      rw [add_assoc, pow_add, ← hd]
      ring
    have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ =
        ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.T')) ^ Er.r0 *
          (U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.w) := by
      rw [hτ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow, map_mul, map_pow]
    have hw : IsUnit ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.w)) :=
      (Er.w_unit.map _).map _
    obtain ⟨u, hu⟩ := hw.pow (κ.N + κ.h + 1)
    have heq : ((U.T2.level κ.L').2.V.presheaf.germ ⊤ x trivial (U.secondTowerToBase.appTop Er.T')) ^ (Er.r0 * (κ.N + κ.h + 1)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx1 τ ^ (κ.N + κ.h + 1) * ↑u⁻¹ := by
      rw [hG, mul_pow, ← hu, mul_assoc, Units.mul_inv, mul_one, ← pow_mul]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hpow
  · obtain ⟨S, i1, i2, φ, hloc, hkill, hli⟩ := hE
    exact ⟨S, i1, i2, φ, hloc, hkill, hli.comp _ (Fin.cast_injective _)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.jacobian_ideals_generated_by_minor_of_principal (p : ℕ) [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsPrincipalAtStalk.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsGeneratedByMinor.{u} p := by
  intro Tr κ Er U hH hK x hx hz U0 χ M AA gv τ Tl g hx1 hAA hτ hgv
  obtain ⟨h1, h2, h3, h4⟩ := hG Tr κ Er U hH hK x hx hz U0 χ M AA gv τ Tl g hx1 hAA hτ hgv
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.exists_minor_span_eq_of_principal _ _ _ _ _ _ h1 h2 h3 h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_jacobian_chart_data_end_of_power_series_end {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsJacobianChartDataPowerSeriesEnd.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsJacobianChartDataEnd.{u} p := by
  intro Tr κ Er U hH hC x hx1 hx2
  obtain ⟨U0, χ, M, AA, gv, τ, Tl, g, hx, h1, h2, h3, h4⟩ := h Tr κ Er U hH hC x hx1 hx2
  exact ⟨U0, χ, M, AA, gv, τ, Tl, g, hx, h1, h2, h3,
    fun f0 J hf hJ hj hn e he => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.endData_of_powerSeriesEndpoint (h4 f0 J hf hJ hj hn e he)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.jacobian_ideals_principal_at_stalk_of_valuatively_principal (p : ℕ) [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsValuativelyPrincipal.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsValuationSeparatingJacobian.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsPrincipalAtStalk.{u} p := by
  intro Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg
  have hreg : IsRegularLocalRing ((U.T2.level κ.L').2.V.presheaf.stalk x) := (U.T2.level κ.L').2.crs.2.2.2.2.1 x
  have : IsDomain ((U.T2.level κ.L').2.V.presheaf.stalk x) := _root_.IsRegularLocalRing.isDomain _
  have : IsIntegrallyClosed ((U.T2.level κ.L').2.V.presheaf.stalk x) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.principal_of_valuative_principal (Er.c - 1) κ.h κ.N _ _ _ (hV Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg)
    (by
      obtain ⟨R, i1, i2, i3, φ, h1, h2, h3⟩ := hP Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg
      exact ⟨R, i1, i2, i3, φ, h1, h2, h3⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.jacobian_ideals_valuatively_principal_of_kernels_principal (p : ℕ) [Fact p.Prime] (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.TowerStalkIdealsPrincipal.{u} p) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeJacobianEqAtStalk.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsValuativelyPrincipal.{u} p := by
  intro Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg
  obtain ⟨d1, d2, h1, h2, e1, e2⟩ := hK Tr κ Er U hH hC x
  refine ⟨d1, d2, h1, h2, fun R _ _ _ φ => ?_⟩
  rw [← e1, ← e2]
  exact hN Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg R φ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.jacobian_ideals_principal_at_stalk_of_valuative_eq (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeJacobianEqAtStalk.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ExistsValuationSeparatingJacobian.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.JacobianIdealsPrincipalAtStalk.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.jacobian_ideals_principal_at_stalk_of_valuatively_principal p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.jacobian_ideals_valuatively_principal_of_kernels_principal p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.towerStalkIdealsPrincipal p) hN) hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.valuative_jacobian_eq_at_stalk_of_first_tower (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeJacobianEqOnFirstTower.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeJacobianEqAtStalk.{u} p := by
  intro Tr κ Er U hH hC x hxF hxZ U0 χ M AA gv τ Tl g hx hD hτ hg R _ _ _ φ
  set ψ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk (U.T2.toBase κ.L') x U0.1 hx with hψ
  have hT2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr U.T2 U.I2 κ.L' κ.Θ2 κ.D2 U.J2 U.K2 := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx1Z : (U.T2.toBase κ.L').base x ∈ (U.firstOpen.π.support : Set U.firstOpen.V) := by
    have h := hxZ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT2 κ.L' le_rfl] at h
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mp h
  obtain ⟨h1, h2⟩ := hN Tr κ Er U hH _ U0 χ M AA gv τ Tl g hx hx1Z hD R (φ.comp ((U.T2.toBase κ.L').stalkMap x).hom)
  have hc : (φ.comp ((U.T2.toBase κ.L').stalkMap x).hom).comp (U.firstOpen.V.presheaf.germ U0.1 _ hx).hom = φ.comp ψ := rfl
  rw [hc] at h1 h2
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) κ.h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA) (ψ τ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) κ.h AA τ).map ψ :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_jacobianIdeal ψ _ _ AA τ).symm
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal (Er.c - 1) κ.h κ.N (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix (U.T2.toBase κ.L') x U0.1 hx AA) (fun a => ψ (gv a)) (ψ τ) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal (Er.c - 1) κ.h κ.N AA gv τ).map ψ :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.map_minorIdeal ψ _ _ _ AA gv τ).symm
  rw [e1, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_map _ _ _ U0 hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.pullbackStalkIdeal_eq_map _ _ _ U0 hx, Ideal.map_map, Ideal.map_map, Ideal.map_map,
    Ideal.map_map]
  exact ⟨h1, h2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeComparison
