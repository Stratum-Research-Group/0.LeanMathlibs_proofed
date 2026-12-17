import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFrameHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PointwiseRelativeSeeing
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace IdealNormContinuity

theorem exists_isOpen_inter_eq_of_continuousOn_idealNorm {K : Type u} [Field K] [Algebra k K] {j j' : ℕ} (F₁ : TorusVarietyWithBoundary k K j) (F₂ : TorusVarietyWithBoundary k K j')
    (S : Set (SeminormPoint k K))
    (h : ∀ J : IdealSheaf k K, IsCoherentIdeal F₁.X J → IsCosupportedIn F₁.X J F₁.π → @ContinuousOn _ _ F₂.normTopology _ (idealNorm F₁.X J) S)
    (N : Set (SeminormPoint k K)) (hN : @IsOpen _ F₁.normTopology N) : ∃ N', @IsOpen _ F₂.normTopology N' ∧ N ∩ S = N' ∩ S := by
  let _ : TopologicalSpace (SeminormPoint k K) := F₂.normTopology
  have hc : @ContinuousOn _ _ F₂.normTopology F₁.normTopology id S := by
    rw [@continuousOn_iff_continuous_domRestrict]
    refine @continuous_iInf_rng _ _ _ _ _ _ |>.2 ?_
    rintro ⟨J, hJ1, hJ2⟩
    refine @continuous_induced_rng _ _ _ _ _ _ _ |>.2 ?_
    exact (h J hJ1 hJ2).domRestrict
  obtain ⟨u, hu, hu'⟩ := (@continuousOn_iff' _ _ F₂.normTopology F₁.normTopology id S).1 hc N hN
  exact ⟨u, hu, hu'⟩

end IdealNormContinuity

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.IdealNormContinuity in
theorem relativeEquivalenceOfLocalizations_of_orderCalculus (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) : RelativeEquivalenceOfLocalizations k := by
  intro B H
  show Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.ExtendsModelFromRegion B.F B.c
  intro J a b I₀ x' x hJ ha hb h₀ hx' hxx hyp
  have hmod : B.F.IsNormalizedBlowup (normalizedBlowup B.space I₀) := ⟨I₀, h₀.1, rfl⟩
  have hMv := L.model.var hmod
  have hvar : IsNormalSeparatedVariety (normalizedBlowup B.space I₀) := hMv.1
  have hopen : IsOpenIn (normalizedBlowup B.space I₀) (normalizedBlowup B.space I₀) := ⟨subset_rfl, fun _ hR => L.var.pt hvar hR⟩
  obtain ⟨F', c', hX, hl, pp⟩ := Fm.locEx B I₀ (normalizedBlowup B.space I₀) h₀ hopen ⟨⊤, L.var.top hvar⟩ hMv.2.1
  obtain ⟨lf1, -, lf3, lf4, -, lf6, lf7⟩ := Fm.localizationProperties B I₀ F' c' hl
  let A' : LocalizedFrame k := ⟨B.K, B.j, F', c', pp⟩
  have hT : F'.tube F'.X = B.F.tube B.space := by
    rw [lf1, hX]; exact hMv.2.2.2.2.1
  have hLL : F'.normalizedTube = B.F.normalizedTube := by
    rw [lf3]
    exact Set.inter_eq_left.2 fun w hw => hT ▸ hw.1
  have hOver : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LiesOver F'.X B.space := hX ▸ hMv.2.2.1.1
  have hmodF : B.F.IsNormalizedBlowup F'.X := ⟨I₀, h₀.1, hX⟩
  have hopenF : IsOpenIn F'.X F'.X := ⟨subset_rfl, fun _ hR => L.var.pt F'.var hR⟩
  have trBF : ∀ N, @IsOpen _ B.F.normTopology N → ∃ N', @IsOpen _ F'.normTopology N' ∧ N ∩ B.F.normalizedTube = N' ∩ B.F.normalizedTube := by
    intro N hN
    have := exists_isOpen_inter_eq_of_continuousOn_idealNorm B.F F' F'.normalizedTube (fun J hJ1 hJ2 => by
      let _ : TopologicalSpace (SeminormPoint k B.K) := F'.normTopology
      have hp := L.idls.pull_idl B.F.var hopenF hOver hJ1
      have hcos : IsCosupportedIn F'.X (pullback B.space J) F'.π := fun R hR => by
        rw [hl.π_eq R hR]; exact hp.2.1 B.F.π hJ2 R hR
      have hcont : @Continuous _ _ F'.normTopology _ (idealNorm F'.X (pullback B.space J)) :=
        continuous_iInf_dom (i := (⟨pullback B.space J, hp.1, hcos⟩ :
          {J : IdealSheaf k B.K // IsCoherentIdeal F'.X J ∧ IsCosupportedIn F'.X J F'.π})) continuous_induced_dom
      refine hcont.continuousOn.congr fun w hw => ?_
      have hwT : w ∈ F'.tube F'.X := (lf3 ▸ hw).2
      obtain ⟨R, hR, c⟩ := hwT.2.2
      exact (L.valuation_point.norm_pull B.F.var F'.var hOver hJ1 ⟨R, hR, c⟩).symm) N hN
    rw [hLL] at this
    exact this
  have trFB : ∀ N, @IsOpen _ F'.normTopology N → ∃ N', @IsOpen _ B.F.normTopology N' ∧ N ∩ B.F.normalizedTube = N' ∩ B.F.normalizedTube := by
    intro N hN
    exact exists_isOpen_inter_eq_of_continuousOn_idealNorm F' B.F B.F.normalizedTube (fun J hJ1 _ => L.tubeTopology.cont hmodF hJ1) N hN
  have cOne : ∀ w ∈ B.F.tube B.space, ∀ R', IsCenterOnBlowup F' (fun R => (R : Set B.K)) w R' ↔ IsCenterOnBlowup B.F I₀ w R' := by
    intro w hw
    obtain ⟨R, c₀, -⟩ := C.cn.ex h₀.1 hw
    have hR : R ∈ F'.X := hX ▸ c₀.1
    exact isCenterOnModel_congr_of_isCenterOnModel C (isAdmissibleIdeal_top (F := F')) (hT ▸ hw) h₀.1 hw (isCenterOnModel_one_of_hasCenter L hR c₀.2) c₀
  have q0 := lf6 I₀ h₀.1
  have HYP : ∀ w ∈ A'.F.normalizedTube, A'.idealNorm (pullback B.space a) w ≤ x * A'.idealNorm (pullback B.space b) w →
      IsEventuallyOnNormalizedTube A'.F (fun w' => A'.IsDominatedAt A'.oneIdeal (pullback B.space J) w' ∧ A'.IsDominatedAt A'.oneIdeal (pullback B.space a) w' ∧
        A'.IsDominatedAt A'.oneIdeal (pullback B.space b) w') w := by
    intro w hw hle
    have hwT : w ∈ F'.tube F'.X := (lf3 ▸ hw).2
    have hwB : w ∈ B.F.normalizedTube := hLL ▸ hw
    have hle' : B.idealNorm a w ≤ x * B.idealNorm b w := by
      have e1 := ((lf6 a ha.1).2.2 w hwT).1
      have e2 := ((lf6 b hb.1).2.2 w hwT).1
      have : idealNorm F'.X (pullback B.space a) w ≤ x * idealNorm F'.X (pullback B.space b) w := hle
      rw [e1, e2] at this; exact this
    obtain ⟨N, hN, hwN, hall⟩ := hyp w hwB hle'
    obtain ⟨N', hN', hEq⟩ := trBF N hN
    have hw' : w ∈ N' ∩ B.F.normalizedTube := hEq ▸ ⟨hwN, hwB⟩
    refine ⟨N', hN', hw'.1, fun w' hw'' => ?_⟩
    have hB' : w' ∈ B.F.normalizedTube := hLL ▸ hw''.2
    have hin : w' ∈ N ∩ B.F.normalizedTube := hEq ▸ ⟨hw''.1, hB'⟩
    have hs := hall w' ⟨hin.1, hB'⟩
    have hwT' : w' ∈ F'.tube F'.X := (lf3 ▸ hw''.2).2
    have hc := cOne w' (hT ▸ hwT')
    exact ⟨(modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT' hc hJ.1).2 hs.1, (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT' hc ha.1).2 hs.2.1,
      (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT' hc hb.1).2 hs.2.2⟩
  obtain ⟨I', hI', seeAll, near⟩ := H I₀ F' c' pp hl (pullback B.space J) (pullback B.space a) (pullback B.space b) x' x
    ((lf6 J hJ.1).2.1 hJ) ((lf6 a ha.1).2.1 ha) ((lf6 b hb.1).2.1 hb) hx' hxx HYP
  obtain ⟨I, d, hI, hext⟩ := lf7 I' hI'
  have qI := lf6 I hI.1
  have sB := C.see.st A'
  have peqTr : ∀ w ∈ B.F.normalizedTube, SeeEachOther F' I' (fun R => (R : Set B.K)) w → SeeEachOther B.F I I₀ w := by
    intro w hwB peq
    have hwL : w ∈ F'.normalizedTube := hLL ▸ hwB
    have hwT : w ∈ F'.tube F'.X := (lf3 ▸ hwL).2
    have hwA : w ∈ B.F.tube B.space := hT ▸ hwT
    have cO := cOne w hwA
    have gdB : IsLogRegularAtCenter F' (fun R => (R : Set B.K)) w :=
      (C.see.ops A' A'.oneIdeal I' I' (isAdmissibleIdeal_top (F := F')) hI'.1 hI'.1 w hwT).2.2.2.2.1 peq.2
    obtain ⟨R, cR, gR⟩ := gdB
    have c₀ : IsCenterOnBlowup B.F I₀ w R := (cO R).1 cR
    have hR : R ∈ F'.X := hX ▸ c₀.1
    obtain ⟨e1, -⟩ := lf4 R (L.valuation_point.cen_loc cR.2) ⟨R, hR, le_rfl, subset_rfl⟩
    have g : IsLogRegular B.boundaryIdeal R := by unfold IsLogRegular at gR ⊢; rw [← e1]; exact gR
    have t1 : ModelControlsIdealAt F' (fun R => (R : Set B.K)) (pullback B.space I₀) w :=
      modelControlsIdealAt_one_of_isPrincipalAt L C Fm.localizationProperties hl pp hwT hR cR.2 g h₀.1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L h₀.1 c₀.1)
    have t2 : ModelControlsIdealAt F' I' (pullback B.space I₀) w :=
      C.see.trans A' I' A'.oneIdeal (pullback B.space I₀) hI' sB.1 (q0.2.1 h₀) w hwT peq.1 t1
    have t3 : B.IsDominatedAt I I₀ w := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT (hext w hwT).2 h₀.1).1 t2
    obtain ⟨η, hη, hg⟩ := C.see.gauss A' A'.oneIdeal (isAdmissibleIdeal_top (F := F')) w hwL ⟨R, cR, gR⟩
    have ηT : η ∈ F'.tube F'.X := (lf3 ▸ hη).2
    have n1 : idealNorm F'.X (pullback B.space I₀) η = idealNorm F'.X (pullback B.space I₀) w := (hg _ q0.1).1 t1
    have n2 : idealNorm F'.X I' η = idealNorm F'.X I' w := (hg I' hI'.1).1 peq.2
    have t4 : ModelControlsIdealAt F' (fun R => (R : Set B.K)) (pullback B.space I) w := by
      refine (hg _ qI.1).2 ?_
      show idealNorm F'.X (pullback B.space I) η = idealNorm F'.X (pullback B.space I) w
      rw [(qI.2.2 η ηT).1, (qI.2.2 w hwT).1, (hext η ηT).1, (hext w hwT).1, n2, ← (q0.2.2 η ηT).1,
        ← (q0.2.2 w hwT).1, n1]
    have t5 : B.IsDominatedAt I₀ I w := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT cO hI.1).1 t4
    exact ⟨t3, t5⟩
  refine ⟨I, hI, fun w hw => ?_, fun w hw hle => ?_⟩
  · have hwL : w ∈ F'.normalizedTube := hLL ▸ hw
    have hwT : w ∈ F'.tube F'.X := (lf3 ▸ hwL).2
    exact (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT (hext w hwT).2 hJ.1).1 (seeAll w hwL)
  · have hwL : w ∈ F'.normalizedTube := hLL ▸ hw
    have hwT : w ∈ F'.tube F'.X := (lf3 ▸ hwL).2
    have hle' : A'.idealNorm (pullback B.space a) w ≤ x' * A'.idealNorm (pullback B.space b) w := by
      show idealNorm F'.X (pullback B.space a) w ≤ x' * idealNorm F'.X (pullback B.space b) w
      rw [((lf6 a ha.1).2.2 w hwT).1, ((lf6 b hb.1).2.2 w hwT).1]; exact hle
    obtain ⟨N', hN', hwN', hall⟩ := near w hwL hle'
    obtain ⟨N, hN, hEq⟩ := trFB N' hN'
    have hw' : w ∈ N ∩ B.F.normalizedTube := hEq ▸ ⟨hwN', hw⟩
    refine ⟨N, hN, hw'.1, fun w' hw'' => ?_⟩
    have hin : w' ∈ N' ∩ B.F.normalizedTube := hEq ▸ hw''
    exact peqTr w' hw''.2 (hall w' ⟨hin.1, hLL ▸ hin.2⟩)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
