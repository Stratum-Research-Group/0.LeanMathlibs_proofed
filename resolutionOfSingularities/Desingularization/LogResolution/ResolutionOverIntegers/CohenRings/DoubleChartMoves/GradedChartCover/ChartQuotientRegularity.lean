import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.SncChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.NaturalPolydiscAlgebraConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.RegularLocalizationComap
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityOfSncCharts end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityOfSncCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityOfSncCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity IsLocalRing

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity.isRegularLocalRing_localization_quotient_definingEquation {p : ℕ} [Fact p.Prime] (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) {n : ℕ} {S : Type u} [CommRing S]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (u : Ideal (S ⧸ Ideal.span {C.definingEquation p})) [hu : u.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime u) := by
  have := C.noeth
  obtain ⟨M, hM, huM⟩ := Ideal.exists_le_maximal u hu.ne_top
  set z := M.comap (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) with hz
  have hzM : z.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hcc : IsAdicComplete C.completionIdeal S := C.complete
  have hx : C.monomial ∈ z := (IsAdicComplete.le_jacobson_bot C.completionIdeal).trans
    (sInf_le (⟨bot_le, hzM⟩ : (⊥ : Ideal S) ≤ z ∧ z.IsMaximal) : (⊥ : Ideal S).jacobson ≤ z) (Ideal.subset_span (by simp))
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hx
  have hα : C.α i ≠ 0 := fun h0 => hzM.ne_top ((Ideal.eq_top_iff_one z).2 (by simpa [h0] using hi))
  have hFFz : C.definingEquation p ∈ z := by
    rw [hz, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact M.zero_mem
  have hmap : z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) = M :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective M
  have hRM : IsRegularLocalRing (Localization.AtPrime M) := by
    have key : ∀ (M' : Ideal (S ⧸ Ideal.span {C.definingEquation p})) [M'.IsPrime],
        z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) = M' → IsRegularLocalRing (Localization.AtPrime M') := by
      intro M' _ h
      subst h
      exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisCoefficients.isRegularLocalRing_localization_quotient_definingEquation hK C {i} ⟨i, Finset.mem_singleton_self i, Nat.one_le_iff_ne_zero.2 hα⟩ z hFFz
        (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact hzM.isPrime.mem_of_pow_mem _ hi)
    exact key M hmap
  have hdisj : Disjoint (M.primeCompl : Set (S ⧸ Ideal.span {C.definingEquation p})) u :=
    Set.disjoint_left.2 fun x hx hxu => hx (huM hxu)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) u hu hdisj
  have hreg := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationAtPrimeIsRegular (Localization.AtPrime M) (u.map (algebraMap _ (Localization.AtPrime M)))
  have hc : (u.map (algebraMap _ (Localization.AtPrime M))).comap (algebraMap _ (Localization.AtPrime M)) = u :=
    IsLocalization.under_map_of_isPrime_disjoint M.primeCompl _ hu hdisj
  have key : ∀ (u' : Ideal (S ⧸ Ideal.span {C.definingEquation p})) [u'.IsPrime],
      (u.map (algebraMap _ (Localization.AtPrime M))).comap (algebraMap _ (Localization.AtPrime M)) = u' →
      IsRegularLocalRing (Localization.AtPrime u') := by
    intro u' _ h
    subst h
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M.primeCompl
        (u.map (algebraMap _ (Localization.AtPrime M)))).toRingEquiv.symm
  exact key u hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity.chartEquationNeZeroAndQuotientRegular_of_kunzRegularity (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartEquationNeZeroAndQuotientRegular Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp _ R D _
  refine ⟨fun q hq _ h0 => ?_, fun u _ => isRegularLocalRing_localization_quotient_definingEquation hK D.c.C u⟩
  obtain ⟨⟨s', hs⟩, hsFF⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 h0
  have : s' = 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion.NaturalPolydiscAlgebra.definingEquation_isSMulRegular D.c.C D.dom (by
    simp only [smul_eq_mul]; rw [mul_zero, mul_comm]; exact hsFF)
  exact hs (this ▸ q.zero_mem)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartRegularity
