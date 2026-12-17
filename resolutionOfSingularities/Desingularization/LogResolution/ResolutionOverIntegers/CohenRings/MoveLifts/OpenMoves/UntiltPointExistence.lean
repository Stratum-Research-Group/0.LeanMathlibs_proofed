import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TubeMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued untiltNorm UntiltRing UntiltField)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
namespace LiesUnder
theorem exists_untiltPoint_lies {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    {red : Λ →+* kb} {e mt : ℕ} {s : Fin e → Λ} {tl : Fin mt → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p kb red s tl φ)
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    {V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV} {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV tl}
    (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (hAC : MonicPolynomialsHaveRoots Vp) (hC : UntiltFieldIsValued Vp)
    (hq : ∀ (P : UntiltPoint Vp Λ KV tl) (Ph : UntiltPoint Vp Λ I.tiltData.Kh tl) (w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ I.tiltData.Kh), IsImageUntiltPoint P Ph → Ph.LiesOver w →
      w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube I.tiltData.T.F I.tiltData.T.F.X → P ∈ boundaryPoints (Vp := Vp) (t := tl) F V)
    (ζ : TubeTiltPoint Vp I.A) : ∃ P, I.LiesOver ζ P := by
  obtain ⟨i, hi⟩ := I.cen ζ
  have hDC : I.prod.tiltChart i ∈ I.tiltData.T.ch := I.prod.tiltChart_mem i
  have hval : ∀ x : (I.prod.tiltChart i).Rb, ∃ c : O, HasValue Vp ζ.1 (I.ib x) c := fun x =>
    hi ⟨I.ib x, by rw [I.prod.A_eq i]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, x.2, rfl⟩))⟩
  have hR : ∀ x : (I.prod.tiltChart i).Rb, (x : I.tiltData.Kb) ∈ (tiltPointComap I.ib ζ.1).R := fun x => (hval x).choose_spec.1
  have hv : ∀ x : I.tiltData.Kb, (tiltPointComap I.ib ζ.1).seminorm x = ζ.1.seminorm (I.ib x) := fun _ => rfl
  obtain ⟨w, hw, hOv⟩ := ζ.2
  obtain ⟨hι1, -, -, -, -, -, -, h7, -⟩ := I.tiltData.clauses
  have hgπ : ((I.prod.tiltChart i).πRb : I.tiltData.Kb) = ∏ a, I.tiltData.tiltCoord a ^ I.tiltData.α a := boundaryGenerator_eq_prod_pow _ hDC
  have hgζ : I.ib (∏ a, I.tiltData.tiltCoord a ^ I.tiltData.α a) ∈ ζ.1.R := hgπ ▸ hR (I.prod.tiltChart i).πRb
  obtain ⟨hwX, hw1, R', ⟨hR'X, hR'b⟩, hc⟩ := hw
  have hζX : ζ.1.R ∈ I.A.F.X := hOv.1 ▸ hwX
  have hζ1 : (1 : I.A.K) ∈ I.A.F.π ζ.1.R := hOv.1 ▸ hw1
  have hpos := isU_of_one_mem_boundaryIdeal I.tiltData.T.Fb I.A.F I.ib I.prod.π_eq _ h7 hζX hζ1 hgζ
  have hle : ∀ x : (I.prod.tiltChart i).Rb, ∀ c, HasValue Vp ζ.1 (I.ib x) c →
      (tiltPointComap I.ib ζ.1).seminorm (x : I.tiltData.Kb) = (Vp.v c : ℝ) := by
    rintro x c ⟨h, hc⟩
    rw [hv]; unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm; rw [dif_pos h, hc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
  obtain ⟨hgR', hnu⟩ := not_isU_of_one_not_mem_pullback I.tiltData.T.Fb I.A.F I.ib I.prod.π_eq _ h7 hR'X hR'b
  have hlt := (hc.2 _ hgR').2.2 hnu
  rw [hOv.2] at hlt
  obtain ⟨τ, hT⟩ := existsChartFormOfTiltPoint Vp Λ I.tiltData.Kh kb I.tiltData.Kb _ (I.prod.tiltChart i) (tiltPointComap I.ib ζ.1)
    (I.tiltData.T.compat _ hDC) hR
    (fun x => by obtain ⟨c, hc⟩ := hval x; rw [hle x c hc]; exact_mod_cast Vp.le_one c)
    (by
      obtain ⟨c, hc⟩ := hval (I.prod.tiltChart i).πRb
      rw [hle _ c hc]
      refine NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h0 => ?_)
      obtain ⟨h, hc⟩ := hc
      rw [Vp.eq_zero c h0, map_zero] at hc
      exact (ζ.1.ker ⟨_, h⟩).1 hc (by
        show IsUnitIn ζ.1.R (I.ib ((I.prod.tiltChart i).πRb : I.tiltData.Kb))
        rw [hgπ]; exact ⟨hpos.1, hpos.2.1, hpos.2.2⟩))
    (by rw [hv, hgπ]; exact hlt)
  obtain ⟨P0, jl, hL0, hcorr, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_corresponds_of_isChartForm (K := I.tiltData.Kh) Vp hAC hB
    (fun n S _ => existsUniqueTeichmullerLift n S) (fun n S _ => teichmullerLiftIsChartLift Vp n S)
    (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.correspondenceIffNearTeichmullerLift Vp n S)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.existsUntiltPointOfLiftOfBoundaryParameters Vp Λ I.tiltData.Kh kb I.tiltData.Kb hB) (I.prod.tiltChart i) _ _ hT
  obtain ⟨P', hL', hsp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_support_mem_spec Vp (I.prod.tiltChart i) P0 jl hL0
  have htube := mem_tube_of_isLift hC I.tiltData.T.F (I.prod.tiltChart i) (I.tiltData.T.chR _ hDC) P' jl hL' hsp
  have hPz := hq (untiltPointComap I.tiltData.ι P') P' (UntiltPointSubalgebra.toLocalSeminorm hC P') (qOver_uRestr I.tiltData.ι hι1 P')
    ⟨rfl, fun _ => rfl⟩ htube
  exact ⟨⟨untiltPointComap I.tiltData.ι P', hPz⟩, P', tiltPointComap I.ib ζ.1, restr_uRestr I.tiltData.ι P', restr_tRestr I.ib ζ.1,
    I.prod.tiltChart i, hDC, jl, _, hL', hT, hcorr⟩
end LiesUnder
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
