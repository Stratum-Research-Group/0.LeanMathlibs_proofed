import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint.isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  refine @NoZeroDivisors.to_isDomain O _ _ ⟨fun {a b} h => ?_⟩
  have hv := congrArg V.v h
  rw [map_mul, map_zero, mul_eq_zero] at hv
  exact hv.imp (V.eq_zero a) (V.eq_zero b)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] : ExistsTiltPointOfChartPoint V Λ K kb Kb := by
  intro D τ htilt
  have hdom := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint.isDomain V
  let τb : (D.S ⧸ Ideal.span {(p : D.S)}) →+* O := Ideal.Quotient.lift _ τ (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero])
  let η₀ : D.Rb →+* O := τb.comp D.ιb
  let g : D.Rb →+* FractionRing O := (algebraMap O (FractionRing O)).comp η₀
  let q : Ideal D.Rb := RingHom.ker η₀
  have hq : q.IsPrime := RingHom.ker_isPrime η₀
  have hker : ∀ a, g a = 0 ↔ a ∈ q := fun a => by
    rw [RingHom.mem_ker]
    exact map_eq_zero_iff _ (IsFractionRing.injective O (FractionRing O))
  have hg : ∀ y : q.primeCompl, IsUnit (g y) := fun y => by
    have hy : η₀ y ≠ 0 := fun h => y.2 (RingHom.mem_ker.2 h)
    exact IsLocalization.map_units (FractionRing O) (⟨η₀ y, mem_nonZeroDivisors_of_ne_zero hy⟩ : nonZeroDivisors O)
  refine ⟨⟨localizationAt D.Rb q, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization D.Rb q g hg,
    fun x => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization_eq_zero_iff D.Rb q g hg hker x⟩,
    fun x => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt _ _ x.2, htilt, ?_⟩
  intro x s hs
  change Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization D.Rb q g hg (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.toLocalization D.Rb q x) = _
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization_toLocalization]
  change algebraMap O (FractionRing O) (τb (D.ιb x)) = _
  rw [← hs, Ideal.Quotient.lift_mk]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
