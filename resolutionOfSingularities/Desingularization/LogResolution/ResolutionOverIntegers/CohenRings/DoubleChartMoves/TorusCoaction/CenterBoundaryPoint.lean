import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace SupportOfCenter
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {Vp : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.SupportOfCenter.mem_and_seminorm_lt_one_of_mem_spanIn (P : UntiltPoint Vp Λ K t) {z R : Subalgebra Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P z) (hRz : R ≤ z) {T : Set K}
    (hT : ∀ t ∈ T, t ∈ z ∧ P.seminorm t < 1) : ∀ f ∈ spanIn R T, f ∈ z ∧ P.seminorm f < 1 := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued (V := Vp)
  intro f hf
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => exact ⟨zero_mem _, by rw [seminorm_zero hC P]; exact one_pos⟩
  | add x y _ _ hx hy =>
    exact ⟨add_mem hx.1 hy.1, (seminorm_add_le_max hC P (c.1 hx.1) (c.1 hy.1)).trans_lt (max_lt hx.2 hy.2)⟩
  | smul r x _ hx =>
    have hrz : (r : K) ∈ z := hRz r.2
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨mul_mem hrz hx.1, ?_⟩
    rw [seminorm_mul hC P (c.1 hrz) (c.1 hx.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (seminorm_nonneg hC P x) (c.2 _ hrz).1) hx.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.SupportOfCenter.v_le_boundaryIdealNorm {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (P : UntiltPoint Vp Λ K t) {x : Subalgebra Λ K} (hx : x ∈ F.X)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x) {h : K} (hh : h ∈ F.π x) : P.seminorm h ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
  refine le_csSup ⟨1, ?_⟩ ⟨x, hx, c, h, hh, rfl⟩
  rintro t ⟨R, hR, cR, f, hf, rfl⟩
  exact (cR.2 f (subset_of_isCoherentIdeal F.var F.idl hR hf)).1

end
end SupportOfCenter

namespace SupportOfCenter
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {Vp : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.SupportOfCenter.one_notMem_pullback_of_norm_lt_one {j : ℕ} (F FV : EquivariantBoundaryVariety Λ K j) (hπ : FV.π = pullback F.X F.π) (P : UntiltPoint Vp Λ K t)
    (hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1) {z : Subalgebra Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P z) : (1 : K) ∉ pullback FV.X FV.π z := by
  have h2 : ∀ R : Subalgebra Λ K, Dominates z R → ∀ g ∈ pullback F.X F.π R, g ∈ z ∧ P.seminorm g < 1 := by
    intro R dR
    apply mem_and_seminorm_lt_one_of_mem_spanIn P c dR.1
    rintro h ⟨x, hx, dx, hh⟩
    have cx := isCenter_of_dominates P c ⟨dx.1.trans dR.1, dx.2.trans dR.2⟩
    exact ⟨dR.1 (dx.1 (subset_of_isCoherentIdeal F.var F.idl hx hh)), (v_le_boundaryIdealNorm F P hx cx hh).trans_lt hlt⟩
  have h1 := mem_and_seminorm_lt_one_of_mem_spanIn P c le_rfl (T := {f | ∃ R ∈ FV.X, Dominates z R ∧ f ∈ FV.π R})
    (by rintro g ⟨R, -, dR, hg⟩; rw [hπ] at hg; exact h2 R dR g hg)
  intro h
  have h3 := h1 1 h
  have hu : IsUnitIn z (1 : K) := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  exact ((c.2 1 h3.1).2.1 h3.2) hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.SupportOfCenter.support_mem_of_isCenter {j : ℕ} (F FV : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (hX : FV.X = V) (hπ : FV.π = pullback F.X F.π)
    (P : UntiltPoint Vp Λ K t) (hPX : P.R ∈ F.X) {z : Subalgebra Λ K} (hz : z ∈ V) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P z) : P.R ∈ V := by
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued (V := Vp)
  have : IsDomain (UntiltRing Vp P.ξ) := (hC P.ξ P.dist).2.1
  obtain ⟨A, hA, hzA, hAV⟩ := exists_isNormalAffineChart_mem_spec FV.var (by rw [hX]; exact hz)
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, eS⟩ := FV.idl A hA hAV
  have hf : f ∈ FV.π z := by rw [eS z hzA]; exact Submodule.subset_span hfS
  rw [hπ] at hf
  obtain ⟨x, hx, dx⟩ : ∃ x ∈ F.X, Dominates z x := by
    by_contra hne
    push Not at hne
    apply hf0
    have e0 : {g | ∃ R ∈ F.X, Dominates z R ∧ g ∈ F.π R} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 (by rintro g ⟨R, hR, dR, -⟩; exact hne R hR dR)
    change f ∈ Submodule.span z _ at hf
    rw [e0, Submodule.span_empty] at hf
    exact (Submodule.mem_bot _).1 hf
  obtain ⟨B, -, hxB, hBX⟩ := exists_isNormalAffineChart_mem_spec F.var hx
  have hBP : B ≤ P.R := (le_of_mem_spec hxB).trans (dx.1.trans c.1)
  obtain ⟨qB, -, eB⟩ := support_mem_spec_of_le hC F.var P hPX hBX hBP
  have hAP : A ≤ P.R := (le_of_mem_spec hzA).trans c.1
  let φ : A →+* UntiltField Vp P.ξ := (P.η : P.R →+* UntiltField Vp P.ξ).comp (Subalgebra.inclusion hAP).toRingHom
  let q : Ideal A := RingHom.ker φ
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  have hmem : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn P.R (a : K) := fun a => P.ker ⟨a, hAP a.2⟩
  have hle : localizationAt A q ≤ P.R := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hAP hy
    · exact (not_not.1 (mt (hmem b).2 hb)).2.2
  have hdom : Dominates P.R (localizationAt A q) := by
    refine ⟨hle, ?_⟩
    rintro y ⟨hy, hnu⟩
    refine ⟨hle hy, fun hu => hnu ?_⟩
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q hq y hy
    have hbu : IsUnitIn P.R (b : K) := not_not.1 (mt (hmem b).2 hb)
    have hau : IsUnitIn P.R (a : K) := by rw [← e]; exact isUnitIn_mul hu hbu
    have ha : a ∉ q := fun h => (hmem a).1 h hau
    refine ⟨hy, hu.2.1, ?_⟩
    have ey : y⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm y⁻¹, ← mul_assoc, mul_inv_cancel₀ hbu.2.1, one_mul]
    rw [ey]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q ha)
  have hzL : z ≤ localizationAt A q := by
    obtain ⟨p0, -, ez⟩ := hzA
    rw [ez]; unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hy)
    · have hbi : (b : K)⁻¹ ∈ z := by rw [ez]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A p0 hb
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact zero_mem _
      have hbu : IsUnitIn P.R (b : K) := ⟨hAP b.2, hb0, c.1 hbi⟩
      exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q (fun h => (hmem b).1 h hbu)
  have hBL : localizationAt B qB ≤ localizationAt A q := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hzL (dx.1 (le_of_mem_spec hxB hy))
    · have hbL : (b : K) ∈ localizationAt A q := hzL (dx.1 (le_of_mem_spec hxB b.2))
      have hbi : (b : K)⁻¹ ∈ P.R := by rw [eB]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt B qB hb
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact zero_mem _
      by_contra hn
      have hnu : (b : K) ∈ nonUnitsIn (localizationAt A q) := ⟨hbL, fun hu => hn hu.2.2⟩
      exact (hdom.2 hnu).2 ⟨hBP b.2, hb0, hbi⟩
  have eP : P.R = localizationAt A q := le_antisymm (eB.le.trans hBL) hle
  have := hAV ⟨q, hq, eP⟩
  rwa [hX] at this

end
end SupportOfCenter

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.centerIsBoundaryPoint (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : HasBoundaryCenterAndSupportMem Vp Λ kb := by
  intro red nt t KV _ _ _ j F FV V ek hS P hP
  obtain ⟨⟨hPX, -, ⟨z, hz, c⟩, hlt⟩, -⟩ := hP
  exact ⟨z, hz, c, SupportOfCenter.one_notMem_pullback_of_norm_lt_one F FV hS.2.2.2.2.2.1 P hlt c,
    SupportOfCenter.support_mem_of_isCenter F FV V hS.2.2.2.1 hS.2.2.2.2.2.1 P hPX hz c⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
