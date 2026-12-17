import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.GradedSectionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousOfWeight
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.AwayEquivProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousFractionLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.GradedEvalModUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

namespace QuotientMapConstants

theorem coeff_mul_mem_zero_of_coeff_mem_zero {E : Type u} [CommRing E] {W : Type} [AddCommGroup W] {pcE : W → Set E} (hp : IsGradingBySubsets pcE)
    {nB : ℕ} {f g : MvPolynomial (Fin nB) E} (hf : ∀ d, f.coeff d ∈ pcE 0) (hg : ∀ d, g.coeff d ∈ pcE 0) (d) :
    (f * g).coeff d ∈ pcE 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_induction _ (fun x => x ∈ pcE 0) (fun a b ha hb => hp.2.2.2 0 a b ha hb) (hp.2.1 0) ?_
  intro x _
  simpa using hp.2.2.1 0 0 _ _ (hf x.1) (hg x.2)

noncomputable def quotientMapConstants {Rb : Type u} [CommRing Rb] (πb : Rb) {N1 : ℕ} (H : MvPolynomial (Fin N1) Rb) :
    Rb ⧸ Ideal.span {πb} →+* AwayModUniformizer πb H :=
  Ideal.quotientMap _ ((algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H)).comp MvPolynomial.C)
    (by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span rfl)

theorem quotientMapConstants_mk {Rb : Type u} [CommRing Rb] (πb : Rb) {N1 : ℕ} (H : MvPolynomial (Fin N1) Rb) (x : Rb) :
    quotientMapConstants πb H (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap _ _ (MvPolynomial.C x : MvPolynomial (Fin N1) Rb)) := by
  simp [quotientMapConstants, Ideal.quotientMap_mk]

end QuotientMapConstants

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.QuotientMapConstants in
theorem existsGradedSectionOnAway : ExistsGradedSectionOnAway.{u} := by
  intro Rb _ πb E _ N1 nB M W _ pc pcE wβ q bP τ h' wθ th hR hth
  obtain ⟨ε, hε, -⟩ := WeightedHomogeneity.existsUniqueEvalModUniformizer Rb πb E N1 nB q bP
  have hcc : MvPolynomial.constantCoeff (τ.h * h') = 1 := by
    rw [map_mul, τ.h0, hR.h'cc, mul_one]
  have hco : ∀ d, (τ.h * h').coeff d ∈ pcE 0 := coeff_mul_mem_zero_of_coeff_mem_zero hR.pcEOK hR.hh hR.h'w
  obtain ⟨H₁, hH₁, hH₁c, hH₁w⟩ := WeightedHomogeneity.existsWeightZeroLiftConstCoeffOne Rb πb E N1 nB W pc wβ q bP ε (τ.h * h') hε hR.pcOK hR.hbP hcc
    (fun d => hR.hq 0 _ (hco d))
  let s : E →+* AwayModUniformizer πb H₁ := (quotientMapConstants πb H₁).comp q
  have hs : IsBaseMapModUniformizer πb H₁ q s := by
    intro e x hx
    simp only [s, RingHom.comp_apply, hx, quotientMapConstants_mk]
  obtain ⟨sb, sb', h1, h2, h3, h4, h5, h6⟩ :=
    WeightedHomogeneity.existsEvalModUniformizerAndInvolution Rb πb E N1 nB q bP ε τ h' H₁ H₁ s hε hH₁ dvd_rfl hs hR.inv
  have hT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedCoefficients.isGraded_evalModUniformizer Rb πb E N1 nB W pc pcE wβ q bP ε τ h' H₁ sb hε hR.pcOK hR.pcEOK hR.hq
    (fun c => (hR.hbP c).2) hR.h'w hH₁ hR.htau h3
  obtain ⟨θB, hθB⟩ := HomogeneousFractionLifts.existsHomogeneousFractionLifts Rb πb E N1 nB M W pc wβ wθ τ H₁ sb th
    (fun m => hT (wθ m) (th m) (hth m))
  exact ⟨ε, H₁, s, sb, sb', θB, hε, hH₁, hH₁c, hH₁w, hs, ⟨h1, h2, h3, h4, h5, h6⟩, hθB⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
