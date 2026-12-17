import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.EquationNonzero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAlongEtale
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.ZeroSectionDomain
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.RegularChartLocalization
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isRegularLocalRing_chart_localization {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) [IsOpenImmersion χ.c]
    (u : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) [u.IsPrime] : IsRegularLocalRing (Localization.AtPrime u) := by
  let x : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) := ⟨u, inferInstance⟩
  have h1 := X.crs.2.2.2.2.1 (χ.c x)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_of_isOpenImmersion χ.c x h1
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso _ x).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_away_domain {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {S₁ : Type u} [CommRing S₁] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁)
    [IsDomain (S ⧸ Ideal.span {C.equation p})]
    (hC1 : ∀ (q : Ideal S) [q.IsPrime], C.equation p ∈ q → algebraMap S (Localization.AtPrime q) (C.equation p) ≠ 0)
    (hC2 : ∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime], IsRegularLocalRing (Localization.AtPrime u)) :
    ∃ g₀ : S₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1 ∧ IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)) := by
  have hreg := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.quotientRegular_of_etaleRegular_of_mvPolynomialRegular _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.regularAscendsAlongEtale _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.mvPolynomialIsRegular p C CB B N G hC1 hC2
  letI := C.τ.toAlgebra
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  haveI : IsNoetherianRing S := Algebra.EssFiniteType.isNoetherianRing (MvPolynomial (Fin n) ℤ) S
  letI := (MvPolynomial.eval₂Hom G.ι₁ G.bv).toAlgebra
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin nB) S) S₁ := G.eft
  haveI : IsNoetherianRing S₁ := Algebra.EssFiniteType.isNoetherianRing (MvPolynomial (Fin nB) S) S₁
  have he : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G) := by
    intro w
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨Ideal.Quotient.mk _ (G.ι₁ s), by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]⟩
  obtain ⟨g₀', -, hg₀', hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionDomain.isDomain_zeroSection_of_surjective (l := 0) (S₁ ⧸ Ideal.span {G.FFn}) (S ⧸ Ideal.span {C.equation p})
    (fun _ : Fin 0 → ℤ => (⊤ : AddSubgroup (S₁ ⧸ Ideal.span {G.FFn}))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G) he
    (fun x hx w => by
      classical
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same
        (ℳ := fun _ : Fin 0 → ℤ => (⊤ : AddSubgroup (S₁ ⧸ Ideal.span {G.FFn}))) (i := w) (x := x) trivial]
      exact hx)
    (fun u _ => _root_.IsRegularLocalRing.isDomain _)
  obtain ⟨g₀, rfl⟩ := Ideal.Quotient.mk_surjective g₀'
  exact ⟨g₀, hg₀', hdom⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.RegularChartLocalization
