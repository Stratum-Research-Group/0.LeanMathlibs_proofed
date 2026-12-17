import Foliation.AllRanks.Global.FoliationFreePatching.Statements
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice
import Foliation.Curves.GlobalStep.BoundaryValuationTubes
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

namespace Foliation.AllRanks.Global.FoliationFreePatching
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep IdealExtension

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem exists_extendedIdeal_of_blowup {W : Model k K} {β : IdealSheaf k K} (hWv : IsNormalVariety W) (hβI : IsCoherentIdeal W β) {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J)
    {V : Model k K} (hV : IsOpenSubspace V (normalizedBlowup W J)) {c : IdealSheaf k K} (hc : IsCoherentIdeal V c) (hcc : IsCosupportedIn V c (pullback W β)) :
    ∃ dd : ℕ, ∃ J' : IdealSheaf k K, IsFrameSupportedIdeal W β J' ∧
      normalizedBlowup V c = {R' | R' ∈ normalizedBlowup W (mulIdeal J J') ∧ ∃ R ∈ V, Dominates R' R} ∧
      IsOpenSubspace (normalizedBlowup V c) (normalizedBlowup W (mulIdeal J J')) ∧
      ∀ w ∈ tube W β V, idealNorm V c w.pt * idealNorm W J w.pt ^ dd = idealNorm W J' w.pt := by
  let F := GradedVarietyWithBoundary.ofVariety W hWv β hβI
  have hps : ∀ R ∈ W, pullback W β R = β R := fun R hR => (ChartProperties.idealSheafAxioms k).pull_self hWv hβI hR
  have hFW : F.IsModel (normalizedBlowup W J) :=
    ⟨J, ⟨hJ.1, trivialGrading_isInvariantIdeal hJ.1, fun R hR => by
      rw [show F.space = W from rfl, show F.π = β from rfl, hps R hR]; exact hJ.2 R hR⟩, rfl⟩
  have hvar := (modelProperties k).isVariety_and_modif_of_isModel hFW
  have hYv : IsNormalVariety (normalizedBlowup W J) := hvar.1
  have hover : LiesOver (normalizedBlowup W J) W := hvar.2.2.1.1
  have hcbar : F.IsAdmissibleIdeal (normalizedBlowup W J) (extendByClosure V c) ∧ ∀ R ∈ V, extendByClosure V c R = c R := by
    rcases V.eq_empty_or_nonempty with hV0 | hV0
    · subst hV0
      have hI : IsCoherentIdeal (normalizedBlowup W J) (extendByClosure ∅ c) := by
        intro A _ _
        refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, ?_⟩
        · intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact one_mem A
        · intro R _
          rw [spanIn_one]
          ext x; simp [extendByClosure]
      refine ⟨⟨hI, trivialGrading_isInvariantIdeal hI, ?_⟩, fun R hR => by simp at hR⟩
      intro R _ f hf
      have hfR : f ∈ R := by
        unfold pullback spanIn at hf
        refine Submodule.span_induction (p := fun y _ => y ∈ R) ?_ ?_ ?_ ?_ hf
        · rintro y ⟨R₀, hR₀, hd, hy⟩; exact hd.1 (((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hWv) hβI hR₀).1 hy)
        · exact R.zero_mem
        · intro a b _ _ ha hb; exact R.add_mem ha hb
        · intro r a _ ha; rw [Subalgebra.smul_def]; exact R.mul_mem r.2 ha
      exact ⟨hfR, 1, by rw [pow_one]; unfold spanIn; exact Submodule.subset_span ⟨hfR, fun R' h => by simp at h⟩⟩
    · exact admissibleIdealExtendsByClosure k K 0 F (normalizedBlowup W J) V c hFW hV hV0
        (fun R hR => let ⟨A, hA, hRA, hAV⟩ := hV.2 R hR; ⟨A, hA, trivialGrading_inv A, hRA, hAV⟩)
        ⟨hc, trivialGrading_isInvariantIdeal hc, hcc⟩
  obtain ⟨⟨hcbI, -, hcbC⟩, hceq⟩ := hcbar
  obtain ⟨d₀, hd₀⟩ := (ChartProperties.normalizedBlowupComp k) hWv hJ.1 hcbI
  obtain ⟨hpull, hnbl⟩ := hd₀ d₀ le_rfl
  set dd := d₀ with hdd

  have hPJ := (ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hYv) hover hJ.1
  have hPJI : IsCoherentIdeal (normalizedBlowup W J) (pullback W J) := hPJ.1
  have hPJC : IsCosupportedIn (normalizedBlowup W J) (pullback W J) (pullback W β) := hPJ.2.1 β hJ.2
  have hPI : IsCoherentIdeal (normalizedBlowup W J) (powIdeal (pullback W J) dd) := ((ChartProperties.idealSheafAxioms k).ops hPJI hPJI).2.2.1 dd
  have hPC : IsCosupportedIn (normalizedBlowup W J) (powIdeal (pullback W J) dd) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hYv) hPJI hPJI hPJC).2.2.2.1 dd
  have hMI : IsCoherentIdeal (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c)) := ((ChartProperties.idealSheafAxioms k).ops hPI hcbI).1
  have hMC : IsCosupportedIn (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c)) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hYv) hPI hcbI hPC).1 hcbC
  have hcg := (ChartProperties.closureExtensionProperties k) hWv hYv hMI
  have hJ'I : IsCoherentIdeal W (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) := hcg.1
  have hJ'C : IsCosupportedIn W (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) β := hcg.2.2.1 β hβI hMC

  have hZv : IsNormalVariety (normalizedBlowup (normalizedBlowup W J) (extendByClosure V c)) := ((ChartProperties.normalizedBlowupChartDescription k).var hYv hcbI).1
  have hZover : LiesOver (normalizedBlowup (normalizedBlowup W J) (extendByClosure V c)) (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hYv hcbI).2.1.1
  have hM_eq : normalizedBlowup (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c)) = normalizedBlowup (normalizedBlowup W J) (extendByClosure V c) := by
    have hm := (ChartProperties.normalizedBlowupProperties k).mul hYv hcbI hPI
    rw [← hm.2, hm.1]
    have hQI : IsCoherentIdeal (normalizedBlowup (normalizedBlowup W J) (extendByClosure V c)) (pullback (normalizedBlowup W J) (powIdeal (pullback W J) dd)) :=
      ((ChartProperties.idealSheafAxioms k).pull_idl hYv (isOpenIn_self hZv) hZover hPI).1
    refine nbl_eq_self_of_principal hZv hQI ?_
    intro R'' hR''
    obtain ⟨R, hR, hd⟩ := hZover R'' hR''
    obtain ⟨g, hg⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hWv hJ.1).2.2.1 R hR
    refine ⟨g ^ dd, ?_⟩
    rw [(ChartProperties.idealSheafAxioms k).pull_at hYv hR (IdealExtension.isLocalSubalgebra_of_mem_isVariety hZv hR'') hd, powIdeal_eq_spanIn_pow hg dd,
      spanIn_over_larger_of_spanIn hd.1]
  have hmain : normalizedBlowup (normalizedBlowup W J) (extendByClosure V c) =
      normalizedBlowup W (mulIdeal J (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c)))) := by
    rw [((ChartProperties.normalizedBlowupProperties k).mul hWv hJ.1 hJ'I).1, (ChartProperties.normalizedBlowupChartDescription k).congr hpull, hM_eq]

  have hnorm : ∀ w : AnalyticFrameLocus W β, idealNorm W (extendByClosure (normalizedBlowup W J) (mulIdeal (powIdeal (pullback W J) dd) (extendByClosure V c))) w.pt =
      idealNorm W J w.pt ^ dd * idealNorm (normalizedBlowup W J) (extendByClosure V c) w.pt := by
    intro w
    obtain ⟨R, ⟨hR, hc⟩, -⟩ := (modelProperties k).existsUnique_center hFW w.2.1
    have hce : ∃ R ∈ normalizedBlowup W J, w.pt.HasCenter R := ⟨R, hR, hc⟩
    rw [← (ChartProperties.valuationPointAxioms k).norm_pull hWv hYv hover hJ'I hce, inorm_congr hpull,
      ((ChartProperties.valuationPointAxioms k).norm_ops hYv hPI hcbI hce).1, ((ChartProperties.valuationPointAxioms k).norm_ops hYv hPJI hPJI hce).2.2.1 dd,
      (ChartProperties.valuationPointAxioms k).norm_pull hWv hYv hover hJ.1 hce]
  refine ⟨dd, _, ⟨hJ'I, hJ'C⟩, ?_, ?_, ?_⟩
  · rw [(ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => (hceq R hR).symm), ((ChartProperties.normalizedBlowupChartDescription k).res hYv hcbI hV).1, hmain]
  · rw [← hmain, (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => (hceq R hR).symm)]
    exact ((ChartProperties.normalizedBlowupChartDescription k).res hYv hcbI hV).2
  · intro w hw
    rw [hnorm w, mul_comm, inorm_congr (fun R hR => (hceq R hR).symm),
      (ChartProperties.valuationPointAxioms k).norm_res hYv hV.1 hw]

theorem mulIdeal_assoc (I J L : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I (mulIdeal J L) R = mulIdeal (mulIdeal I J) L R := by
  have key : ∀ (A B : IdealSheaf k K), mulIdeal A B R =
      ((Submodule.span R (A R) * Submodule.span R (B R) : Submodule R K) : Set K) := by
    intro A B
    unfold mulIdeal spanIn
    rw [Submodule.span_mul_span]
    congr 2
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  simp only [key, Submodule.span_eq, mul_assoc]

theorem mem_nbl_offBoundary_iff {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {J : IdealSheaf k K} (hJ : IsFrameSupportedIdeal W β J)
    (R : Subalgebra k K) : (R ∈ normalizedBlowup W J ∧ (1 : K) ∈ pullback W β R) ↔ (R ∈ W ∧ (1 : K) ∈ β R) :=
  ((modelProperties k).isVariety_and_modif_of_isModel (FrameOfVariety.isModel_nbl hW hβ hJ)).2.2.2.2.2 R

theorem nbl_mulIdeal_over_left {W : Model k K} (hW : IsNormalVariety W) {J J' : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hJ' : IsCoherentIdeal W J') :
    LiesOver (normalizedBlowup W (mulIdeal J J')) (normalizedBlowup W J) := by
  rw [((ChartProperties.normalizedBlowupProperties k).mul hW hJ hJ').1]
  have hY := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ).1
  exact ((ChartProperties.normalizedBlowupChartDescription k).var hY ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hY) ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ).2.1.1 hJ').1).2.1.1

end

theorem normalizedBlowupStaysOpenInModel' : NormalizedBlowupStaysOpenInModel.{u} := by
  intro k K _ _ _ _ W β hW hβ W' Sg hW' hSg c hc hcc
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨J, hJ, rfl⟩ := hW'
  obtain ⟨dd, J', hJ', hpre, hopen, hnorm⟩ := exists_extendedIdeal_of_blowup hW hβ hJ hSg hc hcc
  have hJJ' : IsFrameSupportedIdeal W β (mulIdeal J J') := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ hJ'
  have hYv : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  have hW1v : IsNormalVariety (normalizedBlowup W (mulIdeal J J')) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJJ'.1).1
  have hov1 : LiesOver (normalizedBlowup W (mulIdeal J J')) (normalizedBlowup W J) := nbl_mulIdeal_over_left hW hJ.1 hJ'.1

  have hval : ∀ w ∈ tube W β Sg, negLogIdealNorm Sg c w.pt = negLogIdealNorm W J' w.pt - dd * negLogIdealNorm W J w.pt := by
    intro w hw
    have h := hnorm w hw
    have ha := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hJ w
    have hb := FrameOfVariety.inorm_pos_of_isFrameSupportedIdeal hW hβ hJ' w
    have hapow : 0 < idealNorm W J w.pt ^ dd := pow_pos ha dd
    have hc' : idealNorm Sg c w.pt = idealNorm W J' w.pt / idealNorm W J w.pt ^ dd := by
      rw [eq_div_iff hapow.ne']; exact h
    unfold negLogIdealNorm
    rw [hc', Real.log_div hb.ne' hapow.ne', Real.log_pow]
    ring
  refine ⟨⟨⟨normalizedBlowup W (mulIdeal J J'), ⟨_, hJJ', rfl⟩, hopen⟩, fun R => ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    constructor
    · rintro ⟨hR, h1⟩
      rw [hpre] at hR
      obtain ⟨hR1, R0, hR0, hd⟩ := hR
      have hRW := (mem_nbl_offBoundary_iff hW hβ hJJ' R).1 ⟨hR1, h1⟩
      have hRY := ((mem_nbl_offBoundary_iff hW hβ hJ R).2 hRW).1
      have he : R = R0 := (ChartProperties.normalVarietyProperties k).dom_eq hYv hRY (hSg.1 hR0) (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW1v hR1) (FrameOfVariety.dominates_refl R) hd
      exact ⟨he ▸ hR0, h1⟩
    · rintro ⟨hR, h1⟩
      have hRW := (mem_nbl_offBoundary_iff hW hβ hJ R).1 ⟨hSg.1 hR, h1⟩
      have hR1 := ((mem_nbl_offBoundary_iff hW hβ hJJ' R).2 hRW).1
      rw [hpre]
      exact ⟨⟨hR1, R, hR, FrameOfVariety.dominates_refl R⟩, h1⟩
  ·
    rw [hpre]
    exact FrameOfVariety.tube_preimageModel hW hβ (FrameOfVariety.isModel_nbl hW hβ hJ) (FrameOfVariety.isModel_nbl hW hβ hJJ') hov1 hSg.1
  ·
    refine ⟨negLogIdealNormOnLocus W β W J' - (dd : ℚ) • negLogIdealNormOnLocus W β W J, ?_, fun w hw => ?_⟩
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨J', hJ', rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, hJ, rfl⟩))
    · rw [hval w hw]
      simp [negLogIdealNormOnLocus, Rat.smul_def]
  ·
    obtain ⟨N, hN⟩ := FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ hJ'
    refine ⟨N, fun w hw => ?_⟩
    rw [hval w hw]
    have h1 : negLogIdealNorm W J' w.pt ≤ N := (hN w).2
    have h2 : 0 ≤ negLogIdealNorm W J w.pt := (FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ hJ).choose_spec w |>.1
    have h3 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
    nlinarith
  ·
    intro c' hc' hcc'
    have hS1 : IsOpenSubspace (normalizedBlowup Sg c) (normalizedBlowup W (mulIdeal J J')) := hopen
    obtain ⟨dd2, J'', hJ'', hpre2, -, -⟩ := exists_extendedIdeal_of_blowup hW hβ hJJ' hS1 hc' hcc'
    have hK : IsFrameSupportedIdeal W β (mulIdeal J' J'') := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ' hJ''
    have hSgo : IsOpenSubspace Sg Sg := ⟨subset_rfl, hSg.2⟩
    have hovY : LiesOver (normalizedBlowup W J) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).2.1.1
    have hSgW : LiesOver Sg W := fun R hR => hovY R (hSg.1 hR)
    have hpI := (ChartProperties.idealSheafAxioms k).pull_idl hW hSgo hSgW hK.1
    refine ⟨pullback W (mulIdeal J' J''), hpI.1, hpI.2.1 β hK.2, ?_⟩
    have hpY := (ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hYv) hovY hK.1
    have hres := ((ChartProperties.normalizedBlowupChartDescription k).res hYv hpY.1 hSg).1
    rw [← ((ChartProperties.normalizedBlowupProperties k).mul hW hJ.1 hK.1).1,
      (ChartProperties.normalizedBlowupChartDescription k).congr (W := W) (I := mulIdeal J (mulIdeal J' J'')) (J := mulIdeal (mulIdeal J J') J'')
        (fun R _ => mulIdeal_assoc J J' J'' R)] at hres
    rw [hres, hpre2]
    have hW3v : IsNormalVariety (normalizedBlowup W (mulIdeal (mulIdeal J J') J'')) := ((ChartProperties.normalizedBlowupChartDescription k).var hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJJ' hJ'').1).1
    have hov3 : LiesOver (normalizedBlowup W (mulIdeal (mulIdeal J J') J'')) (normalizedBlowup W (mulIdeal J J')) := nbl_mulIdeal_over_left hW hJJ'.1 hJ''.1
    ext R'
    constructor
    · rintro ⟨hR', R, hR, hd⟩
      rw [hpre] at hR
      obtain ⟨-, R0, hR0, hd0⟩ := hR
      exact ⟨hR', R0, hR0, Seeing.dominates_trans hd hd0⟩
    · rintro ⟨hR', R0, hR0, hd⟩
      obtain ⟨R, hR, hdR⟩ := hov3 R' hR'
      obtain ⟨R0', hR0', hd0'⟩ := hov1 R hR
      have he : R0' = R0 := (ChartProperties.normalVarietyProperties k).dom_eq hYv hR0' (hSg.1 hR0) (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW3v hR')
        (Seeing.dominates_trans hdR hd0') hd
      refine ⟨hR', R, ?_, hdR⟩
      rw [hpre]
      exact ⟨hR, R0, hR0, he ▸ hd0'⟩

end Foliation.AllRanks.Global.FoliationFreePatching
