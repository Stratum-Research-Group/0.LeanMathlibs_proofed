import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusCoordinateScaling
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace TorusParameterExpansion

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations (LocalPresentation HasCoeffsIn)
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension (PointSpace IdealSheaf EquivariantBoundaryVariety)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.pow_lt_self_of_two_le {t : NNReal} (h0 : 0 < t) (h1 : t < 1) {n : ℕ} (hn : 2 ≤ n) : t ^ n < t := by
  calc t ^ n ≤ t ^ 2 := pow_le_pow_of_le_one zero_le h1.le hn
    _ = t * t := by ring
    _ < t * 1 := mul_lt_mul_of_pos_left h1 h0
    _ = t := mul_one t

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.exists_eq_mul_v_sub_one_le_of_v_sub_le {x x' : O} {ρ : NNReal} (hρ : ρ ≤ 1) (hx : x ≠ 0) (h : Vp.v (x' - x) ≤ ρ * Vp.v x) :
    ∃ u, x' = x * u ∧ Vp.v (u - 1) ≤ ρ := by
  have hx0 : 0 < Vp.v x := pos_iff_ne_zero.mpr (fun h0 => hx (Vp.eq_zero _ h0))
  have hle : Vp.v (x' - x) ≤ Vp.v x := h.trans (mul_le_of_le_one_left zero_le hρ)
  obtain ⟨d, hd⟩ := Vp.dvd_of_le (x' - x) x hle
  refine ⟨1 + d, by linear_combination hd, ?_⟩
  rw [show 1 + d - 1 = d by ring]
  rw [hd, map_mul, mul_comm ρ] at h
  exact le_of_mul_le_mul_left h hx0

variable {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.reflTransGen_openMove_or_torusMove_of_close [Desingularization.LogResolution.FFiniteCharPos kb] (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) (z z' : TubeTiltPoint Vp yy.A)
    (e e' : yy.D.A i →+* O) (hv : ∀ x : yy.D.A i, HasValue Vp z.1 x (e x)) (hv' : ∀ x : yy.D.A i, HasValue Vp z'.1 x (e' x))
    (hT0 : e ⟨yy.D.T, yy.D.T_mem i⟩ ≠ 0) (hT1 : Vp.v (e ⟨yy.D.T, yy.D.T_mem i⟩) < 1) (hr : 2 ≤ yy.D.r₀)
    (hX0 : ∀ a, e ⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩ ≠ 0)
    (hX : ∀ a, Vp.v (e' ⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩ - e ⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩) ≤
      Vp.v (e ⟨yy.D.T, yy.D.T_mem i⟩) ^ yy.D.r₀ * Vp.v (e ⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩))
    (hθ : ∀ m, Vp.v (e' ⟨_, radiusCoord_mem_chartAlgebra yy.D i m⟩ - e ⟨_, radiusCoord_mem_chartAlgebra yy.D i m⟩) ≤ Vp.v (e ⟨yy.D.T, yy.D.T_mem i⟩) ^ yy.D.r₀)
    (hres : ∀ x, Vp.v (e' x - e x) ≤ Vp.v (e ⟨yy.D.T, yy.D.T_mem i⟩) ^ yy.D.r₀) :
    Relation.ReflTransGen (fun y y' => yy.dict.omY y y' ∨ yy.dict.torY y y') z z' := by
  classical
  set tT := Vp.v (e ⟨yy.D.T, yy.D.T_mem i⟩) with htT
  have ht0 : 0 < tT := pos_iff_ne_zero.mpr (fun h0 => hT0 (Vp.eq_zero _ h0))
  set ρ := tT ^ yy.D.r₀ with hρdef
  have hρT : ρ < tT := pow_lt_self_of_two_le ht0 hT1 hr
  have hρ1 : ρ < 1 := hρT.trans hT1
  choose u hu hu1 using fun a => exists_eq_mul_v_sub_one_le_of_v_sub_le hρ1.le (hX0 a) (hX a)
  obtain ⟨ζg, g, hmove, hvg, hres', hvT, hgX, hgh⟩ :=
    exists_isOpenMove_scaling_torusCoord yy.A yy.D i (yy.prod.graded i).1 z e hv u hρ1 hu1 hT0 hT1
  have hco : ∀ q : LocalPresentation kb yy.A.K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (yy.D.CA i) yy.D.T q → ∀ f ∈ yy.D.A i,
      HasCoeffsIn (yy.D.A i : Set yy.A.K) (q.τ f) := fun q hq =>
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.mixedPresentationHasCoeffsInChart_of_exists kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ringHomToPowerSeriesUniqueOnPBasis kb) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.existsMixedPresentation kb) yy.A.K (yy.D.A i) (yy.D.CA i) yy.D.T q (yy.D.chart i).1
      (yy.D.etale i).1 (yy.D.sep i).1 (yy.D.T_mem i) hq).1
  have hgT : g ⟨yy.D.T, yy.D.T_mem i⟩ ≠ 0 := by
    intro h0; apply hT0; apply Vp.eq_zero; rw [← hvT, h0, map_zero]
  obtain ⟨q, hq, hmv⟩ := exists_isMixPres_openMove yy.A yy.D i ζg.1 z'.1 g e' hvg hv' hco
    (fun a h => by
      have hs : (⟨_, h⟩ : yy.D.A i) = ⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩ := Subtype.ext (congrFun (yy.D.X_eq i).1 a)
      rw [hs, hgX a, hu a])
    (fun m h => by
      obtain ⟨l, hl⟩ := (yy.D.hom i).1 (Sum.inr (Sum.inl m))
      have h1 := hθ m
      have h2 := hgh ⟨_, h⟩ l hl
      rw [hvT]
      refine lt_of_le_of_lt (v_sub_le_max_v_sub _ (e ⟨_, h⟩) _) (max_lt (lt_of_le_of_lt h1 hρT) ?_)
      rw [Vp.v.map_sub_swap]
      exact lt_of_le_of_lt h2 hρT)
    hρ1 (fun x => le_trans (v_sub_le_max_v_sub _ (e x) _) (max_le (hres x) (by rw [Vp.v.map_sub_swap]; exact hres' x)))
  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inr ((yy.torY_eq z ζg).2 ⟨i, hmove⟩)))
    (Or.inl ((yy.omY_eq ζg z').2 ⟨i, q, Or.inl hq, hmv⟩))

end TorusParameterExpansion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
