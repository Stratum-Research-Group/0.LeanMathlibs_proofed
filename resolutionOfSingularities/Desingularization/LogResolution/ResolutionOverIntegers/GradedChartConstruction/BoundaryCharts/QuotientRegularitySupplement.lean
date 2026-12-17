import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KernelInMaximalIdealSquare
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularitySupplement
section

section

open IsLocalRing

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.formallyEtale_of_bijective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Bijective f) :
    f.FormallyEtale :=
  @Algebra.Etale.formallyEtale R S _ _ f.toAlgebra (RingHom.Etale.of_bijective hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.essFiniteType_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {g : S →+* T}
    (hf : f.EssFiniteType) (hg : g.EssFiniteType) : (g.comp f).EssFiniteType := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.EssFiniteType R S := hf
  have : Algebra.EssFiniteType S T := hg
  exact Algebra.EssFiniteType.comp R S T

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.isRegularRing_of_formallyEtale_essFiniteType (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularAscendsAlongEtale.{u}) {n : ℕ} {S : Type u} [CommRing S]
    (τ : MvPolynomial (Fin n) ℤ →+* S) (hτ : τ.FormallyEtale) (hτ' : τ.EssFiniteType) : IsRegularRing S := by
  let e : MvPolynomial (Fin n) (ULift.{u} ℤ) ≃+* MvPolynomial (Fin n) ℤ :=
    MvPolynomial.mapEquiv (Fin n) ULift.ringEquiv
  have : IsRegularRing (ULift.{u} ℤ) := IsRegularRing.of_ringEquiv (R := ℤ) ULift.ringEquiv.symm
  exact h1 _ S (τ.comp e.toRingHom) (RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.formallyEtale_of_bijective e.bijective) hτ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.essFiniteType_comp (RingHom.FiniteType.of_surjective _ e.surjective).essFiniteType hτ') inferInstance

end

end

section

open IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.map_deformedEquation_eq_equation (p : ℕ) [Fact p.Prime] {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB]
    [CommRing S₁] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient B N).comp G.r) G.FFn = C.equation p := by
  have hι : ∀ s, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient B N).comp G.r) (G.ι₁ s) = s := fun s => by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_structureMap]
  have hb : ∀ i, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient B N).comp G.r) (G.bv i) = 0 := fun i => by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.quotientInverse_var]
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient B N).comp G.r) _
    (fun i => by rw [map_mul, hb, mul_zero]) G.hFFmod
  rw [map_sub, hι, sub_eq_zero] at h
  exact h

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.quotientRegular_of_etaleRegular_of_mvPolynomialRegular (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularAscendsAlongEtale.{u}) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MvPolynomialIsRegular.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularOfChartRegular.{u} := by
  intro p _ n nB l S SB S₁ _ _ _ C CB B N G hFF hreg u _
  have : IsRegularRing S := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.isRegularRing_of_formallyEtale_essFiniteType h1 C.τ C.etale C.eft
  have : IsRegularRing (MvPolynomial (Fin nB) S) := h2 S nB
  have : IsRegularRing S₁ := h1 _ _ _ G.etale G.eft inferInstance
  set π : S₁ →+* S := (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.evalZeroQuotient B N).comp G.r with hπdef
  have hπ : π G.FFn = C.equation p := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.map_deformedEquation_eq_equation p G
  set q : Ideal S := u.comap (Ideal.Quotient.mk (Ideal.span {C.equation p})) with hq
  set P : Ideal (S₁ ⧸ Ideal.span {G.FFn}) := u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G) with hP
  set P₁ : Ideal S₁ := P.comap (Ideal.Quotient.mk (Ideal.span {G.FFn})) with hP₁
  have hP₁q : P₁ = q.comap π := Ideal.ext fun _ => Iff.rfl
  have hFFq : C.equation p ∈ q := by
    show Ideal.Quotient.mk _ (C.equation p) ∈ u
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact u.zero_mem
  have : IsRegularLocalRing (Localization.AtPrime u) := hreg u
  have hFFsq : algebraMap S (Localization.AtPrime q) (C.equation p) ∉ maximalIdeal _ ^ 2 := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.not_mem_maximalIdeal_sq_of_ker_le_span _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective (C.equation p) u) (hFF q hFFq) ?_
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span (C.equation p) u)
    rw [Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hFFnP : G.FFn ∈ P₁ := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G G.FFn ∈ u
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_deformedEquation]
    exact u.zero_mem
  have hf : algebraMap S₁ (Localization.AtPrime P₁) G.FFn ∈ maximalIdeal _ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P₁) P₁ G.FFn).2 hFFnP
  have hφ : Localization.localRingHom P₁ q π hP₁q (algebraMap S₁ _ G.FFn) ∉ maximalIdeal _ ^ 2 := by
    rw [Localization.localRingHom_to_map, hπ]
    exact hFFsq
  have hR := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.isRegularLocalRing_quotient_of_map_not_mem_sq _ hf hφ
  have hker : RingHom.ker (Localization.localRingHom P₁ P (Ideal.Quotient.mk (Ideal.span {G.FFn})) rfl) =
      Ideal.span {algebraMap S₁ (Localization.AtPrime P₁) G.FFn} := by
    refine le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span G.FFn P) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective G.FFn P)))

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularitySupplement
