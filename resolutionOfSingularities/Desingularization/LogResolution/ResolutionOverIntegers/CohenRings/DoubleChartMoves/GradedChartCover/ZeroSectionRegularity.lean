import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KernelInMaximalIdealSquare
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

namespace ZeroSectionRegularity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionRegularity.zeroSection_naturalEquation (p : ℕ) [Fact p.Prime] {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB]
    [CommRing S₁] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C} {N : ℕ}
    (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSection G G.FFn = C.definingEquation p := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.map_eq_zero_of_mem_span_range (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSection G) _
    (fun i => by rw [map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSection_polydiscVar, mul_zero]) G.hFFmod
  rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSection_chartMap, sub_eq_zero] at h
  exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionRegularity.extendedChart (p : ℕ) [Fact p.Prime] {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB]
    [CommRing S₁] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C} {N : ℕ}
    (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p (n + nB) S₁ where
  xs := C.xs.map (Fin.castAddEmb nB)
  xs_ne := C.xs_ne.map
  τ := MvPolynomial.eval₂Hom (Int.castRingHom S₁) (Fin.append (fun i => G.ι₁ (C.coord i)) G.bv)
  fpair := by simpa only [MvPolynomial.eval₂Hom_X'] using G.fpair
  noeth := G.noeth
  α := Fin.append C.α 0
  α_pos := fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    simpa using C.α_pos j hj
  α_zero := fun i hi => by
    revert hi
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i
    · simpa using C.α_zero j fun h => hj (Finset.mem_map.2 ⟨j, h, rfl⟩)
    · simp
  g := G.ι₁ C.g
  complete := by
    have := G.complete
    simpa [Fin.prod_univ_add, StrictLogChart.monomial, map_prod] using this

end ZeroSectionRegularity

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.zeroSectionRegularOfChartRegular_of_kunzRegularity (hK : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSectionRegularOfChartRegular.{u} := by
  intro p _ n nB l S SB S₁ _ _ _ C CB B N G hFF hreg u _
  have hS : ∀ (z : Ideal S) [z.IsPrime], IsRegularLocalRing (Localization.AtPrime z) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity (hK p) C
  have hS₁ : ∀ (z : Ideal S₁) [z.IsPrime], IsRegularLocalRing (Localization.AtPrime z) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity (hK p) (ZeroSectionRegularity.extendedChart p G)
  set π : S₁ →+* S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSection G with hπdef
  have hπ : π G.FFn = C.definingEquation p := ZeroSectionRegularity.zeroSection_naturalEquation p G
  set q : Ideal S := u.comap (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) with hq
  set P : Ideal (S₁ ⧸ Ideal.span {G.FFn}) := u.comap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionQuotient G) with hP
  set P₁ : Ideal S₁ := P.comap (Ideal.Quotient.mk (Ideal.span {G.FFn})) with hP₁
  have hP₁q : P₁ = q.comap π := Ideal.ext fun _ => Iff.rfl
  have := hS q
  have := hS₁ P₁
  have hFFq : C.definingEquation p ∈ q := by
    show Ideal.Quotient.mk _ (C.definingEquation p) ∈ u
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact u.zero_mem
  have : IsRegularLocalRing (Localization.AtPrime u) := hreg u
  have hFFsq : algebraMap S (Localization.AtPrime q) (C.definingEquation p) ∉ maximalIdeal _ ^ 2 := by
    refine Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.not_mem_maximalIdeal_sq_of_ker_le_span _ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective (C.definingEquation p) u) (hFF q hFFq) ?_ (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span (C.definingEquation p) u)
    rw [Localization.localRingHom_to_map, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have hFFnP : G.FFn ∈ P₁ := by
    show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial G G.FFn ∈ u
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ZeroSection.zeroSectionModMonomial_naturalEquation]; exact u.zero_mem
  have hf : algebraMap S₁ (Localization.AtPrime P₁) G.FFn ∈ maximalIdeal _ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P₁) P₁ G.FFn).2 hFFnP
  have hφ : Localization.localRingHom P₁ q π hP₁q (algebraMap S₁ _ G.FFn) ∉ maximalIdeal _ ^ 2 := by
    rw [Localization.localRingHom_to_map, hπ]; exact hFFsq
  have hR := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.isRegularLocalRing_quotient_of_map_not_mem_sq _ hf hφ
  have hker : RingHom.ker (Localization.localRingHom P₁ P (Ideal.Quotient.mk (Ideal.span {G.FFn})) rfl) =
      Ideal.span {algebraMap S₁ (Localization.AtPrime P₁) G.FFn} := by
    refine le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span G.FFn P) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      Localization.localRingHom_to_map, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  exact IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective G.FFn P)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
