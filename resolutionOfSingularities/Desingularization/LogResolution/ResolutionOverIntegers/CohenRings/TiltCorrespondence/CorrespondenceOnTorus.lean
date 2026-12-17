import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Mathlib.RingTheory.WittVector.Complete
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance WittVector NNReal

universe u w

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence.teichmuller_add_sub_mem_span_p (x y : O) :
    WittVector.teichmuller p (x + y) - (WittVector.teichmuller p x + WittVector.teichmuller p y) ∈
      Ideal.span {((p : ℕ) : WittVector p O)} := by
  rw [← ker_constantCoeff, RingHom.mem_ker]
  simp [map_sub, map_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence.untiltNorm_mul_of_isUnit (V : PerfectCompleteValuation p O) (ξ w x : WittVector p O) (hw : IsUnit w) :
    untiltNorm V ξ (w * x) = untiltNorm V ξ x := by
  unfold untiltNorm
  congr 2
  ext c
  exact Ideal.unit_mul_mem_iff_mem (Ideal.span {WittVector.teichmuller p c, ξ}) hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence.v_units_eq_one (V : PerfectCompleteValuation p O) (a : Oˣ) : V.v (a : O) = 1 := by
  have h1 : V.v (a : O) * V.v ((a⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 := V.le_one ((a⁻¹ : Oˣ) : O)
  have h3 := V.le_one (a : O)
  have h4 : 1 ≤ V.v (a : O) := by
    calc (1 : ℝ≥0) = V.v (a : O) * V.v ((a⁻¹ : Oˣ) : O) := h1.symm
      _ ≤ V.v (a : O) * 1 := by gcongr
      _ = V.v (a : O) := mul_one _
  exact le_antisymm h3 h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence.span_pair_mul_left_of_isUnit (a b w : WittVector p O) (hw : IsUnit w) :
    Ideal.span ({w * a, b} : Set (WittVector p O)) = Ideal.span ({a, b} : Set (WittVector p O)) := by
  rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_left_unit hw]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence.teichmuller_prod_zpow_units {J : ℕ} (g : Fin J → Oˣ) (u : Fin J → ℤ) :
    ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (g k)) ^ u k :
        (WittVector p O)ˣ) : WittVector p O) =
      WittVector.teichmuller p ((∏ k, g k ^ u k : Oˣ) : O) := by
  rw [← Units.coe_map (WittVector.teichmuller p : O →* WittVector p O), map_prod]
  simp only [map_zpow]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorusCorrespondence
