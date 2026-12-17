import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DominationAndSpans
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace BallSupremumNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem spec_nonempty (A : Subalgebra k K) : (spec A).Nonempty := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  exact ⟨localizationAt A m, m, hm.isPrime, rfl⟩

variable [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_untiltPoint_mem_boundaryPoints_of_mem_boundaryTube (hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k)
    (hFrameOfOpenTubeEq : FrameOfOpenTubeEq k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (F' : EquivariantBoundaryVariety k K j) (hW : F.IsBlowupModel W)
    (hVW : IsOpenSubspace F'.X W) (hπ : F'.π = pullback F.X F.π) (hBE : TubeCoveredByUntiltPoints Vp t F) {A : PointSpace k K} (hA : A ⊆ F'.X)
    {w : LocalSeminorm k K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F' A) :
    w ∈ F.tube F'.X ∧ ∃ P : UntiltPoint Vp k K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X ∧
      ∃ R ∈ A, IsCenter P R ∧ w.IsCentredAt R ∧ (1 : K) ∉ pullback F.X F.π R := by
  obtain ⟨h1, h2, R, ⟨hRA, hR1⟩, hc⟩ := hw
  have hRV : R ∈ F'.X := hA hRA
  have hwV' : w ∈ F'.tube F'.X := ⟨h1, h2, R, hRV, hc⟩
  have hwV : w ∈ F.tube F'.X := (hFrameOfOpenTubeEq K j j F F' W F'.X hW hVW rfl hπ).1 ▸ hwV'
  have hvar := hM.var hW
  have hwX : w ∈ F.tube F.X := hvar.2.2.2.2.1 ▸ (⟨hwV.1, hwV.2.1, R, hVW.1 hRV, hc⟩ : w ∈ F.tube W)
  have hR1' : (1 : K) ∉ pullback F.X F.π R := fun h => hR1 (by rw [hπ]; exact subset_pullback_pullback_of_mem hRV h)
  have hVv : IsNormalVariety F'.X := hVar.openVar K F'.X W hvar.1 hVW ⟨R, hRV⟩
  have hQ := hvar.2.2.2.1
  have hIdlV : IsCoherentIdeal F'.X (pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  have hops := hPt.norm_ops (W := F'.X) (I := pullback F.X F.π) (J := pullback F.X F.π) (w := w) hVv hIdlV hIdlV
    ⟨R, hRV, hc⟩
  have hlt1 : idealNorm F'.X (pullback F.X F.π) w < 1 :=
    lt_of_le_of_ne hops.2.2.2.2.2.1 (fun h => hR1' ((hops.2.2.2.2.2.2 R hRV hc).1 h))
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver F'.X F.X := fun R' hR' => hvar.2.2.1.1 R' (hVW.1 hR')
  have e3 : idealNorm F'.X (pullback F.X F.π) w = idealNorm F.X F.π w := hPt.norm_pull F.var hVv hOv F.idl ⟨R, hRV, hc⟩
  have hlt : idealNorm F.X F.π w < 1 := e3 ▸ hlt1
  obtain ⟨P, hP⟩ := hBE w ⟨hwX, hlt⟩
  exact ⟨hwV, P, hP, ⟨GaussPoint.mem_untiltTube_of_mem_boundaryTube hP ⟨hwV, hlt⟩, (GaussPoint.untiltIdealNorm_eq_idealNorm hP _ _).trans_lt hlt⟩, R, hRA,
    (GaussPoint.isCenter_iff_isCenteredAt hP).2 hc, hc, hR1'⟩

theorem exists_mem_boundaryTube_of_mem_boundaryPoints (hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hFrameOfOpenTubeEq : FrameOfOpenTubeEq k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} (F' : EquivariantBoundaryVariety k K j) (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace F'.X W)
    (hπ : F'.π = pullback F.X F.π) {P : UntiltPoint Vp k K t} (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X) :
    ∃ w : LocalSeminorm k K, P.LiesOver w ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F' F'.X ∧
      ∃ R ∈ F'.X, IsCenter P R ∧ (1 : K) ∉ pullback F.X F.π R := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hov : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P) := ⟨rfl, fun _ => rfl⟩
  obtain ⟨hu, hlt⟩ := hP
  obtain ⟨⟨h1, h2, R, hR, hc⟩, -⟩ := GaussPoint.mem_boundaryTube_of_mem_untiltTube hov hu
  have hwV' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P ∈ F'.tube F'.X :=
    (hFrameOfOpenTubeEq K j j F F' W F'.X hW hVW rfl hπ).1.symm ▸
      (⟨h1, h2, R, hR, hc⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P ∈ F.tube F'.X)
  have hR1 : (1 : K) ∉ pullback F.X F.π R :=
    BoundaryComponentGluing.one_notMem_pullback_of_untiltIdealNorm_lt_one hC hPt hM hW hlt (hVW.1 hR) ((GaussPoint.isCenter_iff_isCenteredAt hov).2 hc)
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P, hov, ⟨hwV'.1, hwV'.2.1, R, ⟨hR, fun h => hR1 ?_⟩, hc⟩, R, hR,
    (GaussPoint.isCenter_iff_isCenteredAt hov).2 hc, hR1⟩
  rw [hπ] at h; exact pullback_pullback_subset _ _ _ _ h

end

theorem idealOfLocalChartData_of_existsIdealOfLocalRootsOfMaxNorm (k : Type u) [CommRing k] (hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hVar : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k)
    (hFO : FrameOfHomogeneousOpen k) (hFrameOfOpenTubeEq : FrameOfOpenTubeEq k) (hGl : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm k) : IdealOfLocalChartData k := by
  intro K _ _ _ p _ O _ _ _ Vp m t j F V G hBE hWV hInv hG0 hloc
  obtain ⟨W, hW, hVW⟩ := hWV
  rcases V.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, fun _ => ∅, one_pos, ?_, fun R hR => absurd hR (Set.notMem_empty R), fun P hP => ?_⟩
    · intro A _ hAV
      obtain ⟨R, hR⟩ := spec_nonempty A
      exact absurd (hAV hR) (Set.notMem_empty R)
    · obtain ⟨⟨-, -, ⟨R, hR, -⟩, -⟩, -⟩ := hP
      exact absurd hR (Set.notMem_empty R)
  obtain ⟨F', hX, -, hπ, -⟩ := hFO K j F W V hW hVW hne hInv
  subst hX
  classical
  let Gw : LocalSeminorm k K → ℝ := fun w =>
    if h : ∃ P : UntiltPoint Vp k K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X then G h.choose else 1
  have hGw : ∀ w (h : ∃ P : UntiltPoint Vp k K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X), Gw w = G h.choose :=
    fun w h => dif_pos h
  have key : ∀ R ∈ F'.X, (1 : K) ∉ pullback F.X F.π R → ∃ Ach : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧
      R ∈ spec Ach ∧ spec Ach ⊆ F'.X ∧ ∃ (d : ℕ) (T' : Finset K), 0 < d ∧ (∀ f ∈ T', f ∈ Ach) ∧
        IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T' : Set K)) (pullback F.X F.π) ∧
        ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F' (spec Ach), Gw w ^ d = ⨆ f ∈ T', w.v f := by
    intro R hR hR1
    obtain ⟨Ach, hch, hRA, hAV, d, T', hd, hT, hcos, hval⟩ := hloc R hR hR1
    refine ⟨Ach, hch, hRA, hAV, d, T', hd, hT, hcos, fun w hw => ?_⟩
    obtain ⟨-, P, hov, hPpts, R', hR'A, hc, -, -⟩ := exists_untiltPoint_mem_boundaryPoints_of_mem_boundaryTube hPt hM hVar hFrameOfOpenTubeEq F' hW hVW hπ hBE hAV hw
    have hex : ∃ P : UntiltPoint Vp k K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X := ⟨P, hov, hPpts⟩
    have hov0 := hex.choose_spec.1
    have hc0 : IsCenter hex.choose R' :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hov0).2 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hov).1 hc)
    rw [hGw w hex, hval _ hex.choose_spec.2 ⟨R', hR'A, hc0⟩]
    simp only [hov0.2]
  have hposZ : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F' F'.X, 0 < Gw w := by
    intro w hw
    obtain ⟨hwF, P, hov, hPpts, R, hRV, -, hcw, hR1⟩ := exists_untiltPoint_mem_boundaryPoints_of_mem_boundaryTube hPt hM hVar hFrameOfOpenTubeEq F' hW hVW hπ hBE subset_rfl hw
    obtain ⟨Ach, -, hRA, hAV, d, T', hd, hT, hcos, hval⟩ := key R hRV hR1
    have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F' (spec Ach) :=
      ⟨hw.1, hw.2.1, R, ⟨hRA, fun h => hR1 (by rw [hπ] at h; exact pullback_pullback_subset _ _ _ _ h)⟩, hcw⟩
    have e := hval w hwA
    have hs : 0 < ⨆ f ∈ T', w.v f := by
      have hcR := hcos R hRA
      obtain ⟨q, -, rfl⟩ := hRA
      exact iSup_toFun_pos_of_boundaryIdeal_subset_radicalIn hPt hM hVar hW hVW hwF hRV hcw (fun f hf => le_localizationAt Ach q (hT f hf)) hcR
    have hex : ∃ P : UntiltPoint Vp k K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X := ⟨P, hov, hPpts⟩
    have hge : 0 ≤ Gw w := by rw [hGw w hex]; exact hG0 _ hex.choose_spec.2
    refine lt_of_le_of_ne hge (fun h => ?_)
    rw [← h, zero_pow hd.ne'] at e
    linarith
  have hO : IsOpenSubspace F'.X F'.X := ⟨subset_rfl, hVW.2⟩
  obtain ⟨d0, J0, hd0, hJ0, hJ0c, hJ0eq⟩ := hGl K j F' F'.X Gw hO hposZ (fun R hR h1 => by
    obtain ⟨Ach, hch, hRA, hAV, d, T', hd, hT, hcos, hval⟩ :=
      key R hR (fun h => h1 (by rw [hπ]; exact subset_pullback_pullback_of_mem hR h))
    exact ⟨Ach, hch, hRA, hAV, d, T', hd, hT,
      fun R' hR' f hf => hcos R' hR' (pullback_pullback_subset _ _ _ _ (by rw [hπ] at hf; exact hf)), hval⟩)
  refine ⟨d0, J0, hd0, hJ0, fun R hR f hf => hJ0c R hR (by rw [hπ]; exact subset_pullback_pullback_of_mem hR hf), fun P hP => ?_⟩
  obtain ⟨w, hov, hwT, R, hRV, hc, hR1⟩ := exists_mem_boundaryTube_of_mem_boundaryPoints hPt hM hFrameOfOpenTubeEq F' hW hVW hπ hP
  have hex : ∃ P : UntiltPoint Vp k K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F F'.X := ⟨P, hov, hP⟩
  have hGwP : Gw w = G P := by
    rw [hGw w hex]
    obtain ⟨Ach, -, hRA, -, d, T', hd, -, -, hval⟩ := hloc R hRV hR1
    have hc0 : IsCenter hex.choose R :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hex.choose_spec.1).2 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hov).1 hc)
    have e3 : G hex.choose ^ d = G P ^ d := by
      rw [hval _ hex.choose_spec.2 ⟨R, hRA, hc0⟩, hval P hP ⟨R, hRA, hc⟩]
      simp only [← hex.choose_spec.1.2, ← hov.2]
    exact (pow_left_inj₀ (hG0 _ hex.choose_spec.2) (hG0 P hP) hd.ne').1 e3
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hov, ← hJ0eq w hwT, hGwP]

end BallSupremumNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
