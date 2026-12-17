import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.IdealClosureToModel

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem mulIdeal_eq_spanIn_mul_of_principal {I J : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (hI : I R = spanIn R {a})
    (hJ : J R = spanIn R {b}) : mulIdeal I J R = spanIn R {a * b} := by
  unfold mulIdeal
  rw [hI, hJ]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have : r • a * s • b = (r * s) • (a * b) := by
      simp only [Algebra.smul_def]; rw [map_mul]; ring
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro f rfl
    exact Submodule.subset_span ⟨a, Submodule.subset_span rfl, b, Submodule.subset_span rfl, rfl⟩

theorem isCosupportedIn_trans_of_isCoherentIdeal {W : Model k K} (hW : IsNormalVariety W) {I J π : IdealSheaf k K} (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J)
    (hπ : IsCoherentIdeal W π) (hJI : IsCosupportedIn W J I) (hIπ : IsCosupportedIn W I π) : IsCosupportedIn W J π := by
  obtain ⟨M₀, hM₀⟩ := (ChartProperties.idealSheafAxioms k).pow_le hW hJ hI hJI
  obtain ⟨M₁, hM₁⟩ := (ChartProperties.idealSheafAxioms k).pow_le hW hI hπ hIπ
  intro R hR f hf
  have hfR : f ∈ R := isCoherentIdeal_subset hW hπ hR hf
  have h1 : f ^ M₁ ∈ I R := hM₁ M₁ le_rfl R hR
    (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M₁)
  have h2 : (f ^ M₁) ^ M₀ ∈ J R := hM₀ M₀ le_rfl R hR
    (Submodule.pow_mem_pow _ (Submodule.subset_span h1) M₀)
  exact ⟨hfR, M₁ * M₀, by rw [pow_mul]; exact Submodule.subset_span h2⟩

theorem isCosupportedIn_pull_of_isCosupportedIn {W V : Model k K} (hW : IsNormalVariety W) {β J : IdealSheaf k K} (hβ : IsCoherentIdeal W β) (hV : V ⊆ W)
    (h : IsCosupportedIn V J β) : IsCosupportedIn V J (pullback W β) := by
  intro R hR; rw [(ChartProperties.idealSheafAxioms k).pull_self hW hβ (hV hR)]; exact h R hR

theorem isModel_nbl_of_isFrameSupportedIdeal {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {J : IdealSheaf k K}
    (h : IsFrameSupportedIdeal W β J) : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel (normalizedBlowup W J) :=
  ⟨J, ⟨h.1, trivialGrading_isInvariantIdeal h.1, isCosupportedIn_pull_of_isCosupportedIn hW hβ subset_rfl h.2⟩, rfl⟩

theorem isCosupportedInNonGoodLocus_of_isCosupportedIn_pull {D : Derivation k K K} {X W V : Model k K} {β c : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (hV : IsNormalVariety V) (hVW : LiesOver V W) (hc : IsCoherentIdeal V c)
    (hcc : IsCosupportedIn V c (pullback W β)) : IsCosupportedInNonGoodLocus D X V c := by
  have hWv := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  obtain ⟨J₀, hJ₀, -, hWeq, -⟩ := hF.1
  have hWX : LiesOver W X := by rw [hWeq]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hX.1 hJ₀).2.1.1
  have hVX : LiesOver V X := over_trans hVW hWX
  have hπV : IsCoherentIdeal V (nonGoodIdealPullback D X) := ((ChartProperties.idealSheafAxioms k).pull_idl hX.1 (isOpenIn_self hV) hVX hX.2.1).1
  have hβV := (ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hV) hVW hF.2.1
  have hβc : IsCosupportedIn V (pullback W β) (pullback W (nonGoodIdealPullback D X)) := hβV.2.1 _ hF.2.2.1
  have hβc' : IsCosupportedIn V (pullback W β) (nonGoodIdealPullback D X) := by
    intro R hR
    have e : pullback W (pullback X (nonGoodLocusIdeal D X)) R = pullback X (nonGoodLocusIdeal D X) R :=
      (ChartProperties.idealSheafAxioms k).pull_pull hX.1 hWv hWX (Seeing.isLocalSubalgebra_of_mem_isVariety hV hR) (hVW R hR)
    show pullback X (nonGoodLocusIdeal D X) R ⊆ _
    rw [← e]; exact hβc R hR
  exact ⟨hc, isCosupportedIn_trans_of_isCoherentIdeal hV hβV.1 hc hπV hcc hβc'⟩

theorem isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull {D : Derivation k K K} {X W W' V : Model k K} {β c : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (hW' : IsNormalVariety W') (hW'W : LiesOver W' W) (hV : IsOpenSubspace V W') (hc : IsCoherentIdeal V c)
    (hcc : IsCosupportedIn V c (pullback W β)) : IsCosupportedInNonGoodLocus D X V c := by
  rcases V.eq_empty_or_nonempty with h0 | hne
  · exact ⟨hc, fun R hR => by rw [h0] at hR; exact absurd hR (Set.notMem_empty R)⟩
  · exact isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF ((ChartProperties.normalVarietyProperties k).openVar K V W' hW' hV hne) (fun R hR => hW'W R (hV.1 hR)) hc hcc

theorem pull_addIdeal_mulIdeal_eq {W V : Model k K} (hW : IsNormalVariety W) (hV : IsNormalVariety V) (hVW : LiesOver V W)
    {A B C E : IdealSheaf k K} {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hSV : ∃ R ∈ V, Dominates S R) :
    pullback W (addIdeal (mulIdeal A B) (mulIdeal C E)) S =
      pullback V (addIdeal (mulIdeal (pullback W A) (pullback W B)) (mulIdeal (pullback W C) (pullback W E))) S := by
  obtain ⟨R, hR, hd⟩ := hSV
  obtain ⟨R₀, hR₀, hd0⟩ := hVW R hR
  have hSW : ∃ R ∈ W, Dominates S R := ⟨R₀, hR₀, Seeing.dominates_trans hd hd0⟩
  have oW := (ChartProperties.idealSheafAxioms k).pull_ops (I := mulIdeal A B) (J := mulIdeal C E) hW hS hSW
  have oW1 := (ChartProperties.idealSheafAxioms k).pull_ops (I := A) (J := B) hW hS hSW
  have oW2 := (ChartProperties.idealSheafAxioms k).pull_ops (I := C) (J := E) hW hS hSW
  have oV := (ChartProperties.idealSheafAxioms k).pull_ops (I := mulIdeal (pullback W A) (pullback W B)) (J := mulIdeal (pullback W C) (pullback W E)) hV hS
    ⟨R, hR, hd⟩
  have oV1 := (ChartProperties.idealSheafAxioms k).pull_ops (I := pullback W A) (J := pullback W B) hV hS ⟨R, hR, hd⟩
  have oV2 := (ChartProperties.idealSheafAxioms k).pull_ops (I := pullback W C) (J := pullback W E) hV hS ⟨R, hR, hd⟩
  have pp : ∀ I : IdealSheaf k K, pullback V (pullback W I) S = pullback W I S := fun I =>
    (ChartProperties.idealSheafAxioms k).pull_pull hW hV hVW hS ⟨R, hR, hd⟩
  rw [oW.2.1, oV.2.1]
  unfold addIdeal
  rw [oW1.1, oW2.1, oV1.1, oV2.1]
  unfold mulIdeal
  rw [pp A, pp B, pp C, pp E]

theorem sees_of_forall_dominates {W W' V V' : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    (hVW' : V ⊆ W') {β : IdealSheaf k K} {p : IdealQuotientPresentation k K} (hS : SeesPresentation W β V p)
    (hV' : ∀ R' ∈ V', IsLocalSubalgebra R' ∧ ∃ R ∈ V, Dominates R' R) : SeesPresentation W β V' p := by
  refine ⟨hS.1, fun R' hR' => ?_⟩
  obtain ⟨hl, R, hR, hd⟩ := hV' R' hR'
  obtain ⟨R₀, hR₀, hd0⟩ := hO R (hVW' hR)
  have hRl := Seeing.isLocalSubalgebra_of_mem_isVariety hW' (hVW' hR)
  obtain ⟨e₁, he₁⟩ := (hS.2 R hR).1
  obtain ⟨e₂, he₂⟩ := (hS.2 R hR).2
  exact ⟨⟨e₁, pull_principal_of_dominates hW _ hR₀ hRl hl hd0 hd he₁⟩, ⟨e₂, pull_principal_of_dominates hW _ hR₀ hRl hl hd0 hd he₂⟩⟩

theorem seesPresentationStrongly_of_forall_dominates {W W' V V' : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    (hVW' : V ⊆ W') {β : IdealSheaf k K} {p p' : IdealQuotientPresentation k K} (hS : SeesPresentationStrongly W β V p p')
    (hV' : ∀ R' ∈ V', IsLocalSubalgebra R' ∧ ∃ R ∈ V, Dominates R' R) : SeesPresentationStrongly W β V' p p' :=
  ⟨sees_of_forall_dominates hW hW' hO hVW' hS.1 hV', sees_of_forall_dominates hW hW' hO hVW' hS.2.1 hV', hS.2.2⟩

theorem minPair_fn_eq_min {W : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {p p' : IdealQuotientPresentation k K}
    (hp : p.IsFrameSupported W β) (hp' : p'.IsFrameSupported W β) (hN : p.N = p'.N) :
    (IdealQuotientPresentation.minPair p p').toFun W β = fun w => min (p.toFun W β w) (p'.toFun W β w) := by
  funext w
  have hc0 : ∃ R ∈ W, w.pt.HasCenter R := w.2.1.2.2
  have hFW : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W := ((modelProperties k).isModel_self _).1
  have pos : ∀ {I : IdealSheaf k K}, IsFrameSupportedIdeal W β I → 0 < idealNorm W I w.pt := fun hI =>
    (modelProperties k).idealNorm_pos hFW (isOpenIn_self hW) hI.1 (isCosupportedIn_pull_of_isCosupportedIn hW hβ subset_rfl hI.2) w.2.1
  have h1 := pos hp.1; have h2 := pos hp.2.1; have h3 := pos hp'.1; have h4 := pos hp'.2.1
  have n14 := (ChartProperties.valuationPointAxioms k).norm_ops hW hp.1.1 hp'.2.1.1 hc0
  have n23 := (ChartProperties.valuationPointAxioms k).norm_ops hW hp.2.1.1 hp'.1.1 hc0
  have n24 := (ChartProperties.valuationPointAxioms k).norm_ops hW hp.2.1.1 hp'.2.1.1 hc0
  have nadd := (ChartProperties.valuationPointAxioms k).norm_ops hW ((ChartProperties.idealSheafAxioms k).ops hp.1.1 hp'.2.1.1).1
    ((ChartProperties.idealSheafAxioms k).ops hp.2.1.1 hp'.1.1).1 hc0
  have hN0 : (0 : ℝ) < p.N := by exact_mod_cast hp.2.2
  show (- Real.log (idealNorm W (addIdeal (mulIdeal p.J₁ p'.J₂) (mulIdeal p.J₂ p'.J₁)) w.pt) -
      - Real.log (idealNorm W (mulIdeal p.J₂ p'.J₂) w.pt)) / (p.N : ℝ) =
    min ((- Real.log (idealNorm W p.J₁ w.pt) - - Real.log (idealNorm W p.J₂ w.pt)) / p.N)
      ((- Real.log (idealNorm W p'.J₁ w.pt) - - Real.log (idealNorm W p'.J₂ w.pt)) / p'.N)
  rw [nadd.2.1, n14.1, n23.1, n24.1, ← hN, min_div_div_right hN0.le]
  congr 1
  set a := idealNorm W p.J₁ w.pt; set b := idealNorm W p.J₂ w.pt
  set c := idealNorm W p'.J₁ w.pt; set d := idealNorm W p'.J₂ w.pt
  have lad : Real.log (a * d) = Real.log a + Real.log d := Real.log_mul h1.ne' h4.ne'
  have lbc : Real.log (b * c) = Real.log b + Real.log c := Real.log_mul h2.ne' h3.ne'
  have lbd : Real.log (b * d) = Real.log b + Real.log d := Real.log_mul h2.ne' h4.ne'
  rcases le_total (a * d) (b * c) with h | h
  · rw [max_eq_right h, lbc, lbd]
    have := (Real.log_le_log_iff (mul_pos h1 h4) (mul_pos h2 h3)).2 h
    rw [lad, lbc] at this
    rw [min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, lad, lbd]
    have := (Real.log_le_log_iff (mul_pos h2 h3) (mul_pos h1 h4)).2 h
    rw [lad, lbc] at this
    rw [min_eq_left (by linarith)]; ring

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem minPresentationBlowupPreGood_of_blowupOfInvariantIdealPreGood_invariantIdealBasicProperties (h1 : BlowupOfInvariantIdealPreGood.{u}) (h2 : InvariantIdealBasicProperties.{u}) : MinPresentationBlowupPreGood.{u} := by
  intro k K _ _ _ _ D X W β hX hF W' V hW' hPG p p' hp hp' hN
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨J, hJ, rfl⟩ := hW'
  obtain ⟨hYv, hYmod⟩ := isFrameBlowupModel_isVariety_modif hWv ⟨J, hJ, rfl⟩
  have hYover : LiesOver (normalizedBlowup W J) W := hYmod.1
  have hVo : IsOpenSubspace V (normalizedBlowup W J) := hPG.1
  have hVV : IsOpenSubspace V V := Seeing.isOpenIn_self_of_isOpenIn hVo
  have hVover : LiesOver V W := fun R hR => hYover R (hVo.1 hR)
  have hpI : ∀ {I : IdealSheaf k K}, IsFrameSupportedIdeal W β I → IsCoherentIdeal V (pullback W I) ∧ IsCosupportedIn V (pullback W I) (pullback W β) :=
    fun hI => let h := (ChartProperties.idealSheafAxioms k).pull_idl hWv hVV hVover hI.1; ⟨h.1, h.2.1 β hI.2⟩
  obtain ⟨ha₁, ha₁c⟩ := hpI hp.1.1
  obtain ⟨ha₂, ha₂c⟩ := hpI hp.1.2.1
  obtain ⟨hb₁, hb₁c⟩ := hpI hp'.1.1
  obtain ⟨hb₂, hb₂c⟩ := hpI hp'.1.2.1
  have hm1 : IsCoherentIdeal V (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) := ((ChartProperties.idealSheafAxioms k).ops ha₁ hb₂).1
  have hm1c : IsCosupportedIn V (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos hVV ha₁ hb₂ ha₁c).1 hb₂c
  have hm2 : IsCoherentIdeal V (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)) := ((ChartProperties.idealSheafAxioms k).ops ha₂ hb₁).1
  have hm2c : IsCosupportedIn V (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)) (pullback W β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos hVV ha₂ hb₁ ha₂c).1 hb₁c
  have hcI := ((ChartProperties.idealSheafAxioms k).ops hm1 hm2).2.1
  have hcC := ((ChartProperties.idealSheafAxioms k).ops_cos hVV hm1 hm2 hm1c).2.1
  have hZ := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYover hVo hcI hcC
  have hZm1 := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYover hVo hm1 hm1c
  have hZm2 := isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hYv hYover hVo hm2 hm2c

  have hJZ : IsCosupportedInNonGoodLocus D X W J :=
    isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hWv (fun R hR => ⟨R, hR, Seeing.dominates_refl R⟩) (isOpenIn_self hWv) hJ.1 (isCosupportedIn_pull_of_isCosupportedIn hWv hβ subset_rfl hJ.2)
  obtain ⟨-, hcl, -, hYA', -, -⟩ := closureIdealBlowupIsModel k K D X W W hX hF.1 (isOpenIn_self hWv) J hJZ
  have hYA : IsPrincipalizingBlowupModel D X (normalizedBlowup W J) := by rwa [(ChartProperties.normalizedBlowupChartDescription k).congr hcl] at hYA'

  obtain ⟨-, h2ii, h2iii⟩ := h2 k K D X (normalizedBlowup W J) V hX hYA hPG
  have hinv1 : IsInvariantIdeal D X (normalizedBlowup W J) V (mulIdeal (pullback W p.J₁) (pullback W p'.J₂)) := h2ii _ hZm1 (fun R hR => by
    obtain ⟨e, he⟩ := (hp.2 R hR).1; obtain ⟨e', he'⟩ := (hp'.2 R hR).2
    exact ⟨e * e', mulIdeal_eq_spanIn_mul_of_principal he he'⟩)
  have hinv2 : IsInvariantIdeal D X (normalizedBlowup W J) V (mulIdeal (pullback W p.J₂) (pullback W p'.J₁)) := h2ii _ hZm2 (fun R hR => by
    obtain ⟨e, he⟩ := (hp.2 R hR).2; obtain ⟨e', he'⟩ := (hp'.2 R hR).1
    exact ⟨e * e', mulIdeal_eq_spanIn_mul_of_principal he he'⟩)
  have hinv := (h2iii _ _ hZm1 hZm2 hinv1 hinv2).1
  obtain ⟨hbpg, -⟩ := h1 k K D X (normalizedBlowup W J) V hX hYA hPG _ hZ hinv

  obtain ⟨dd₀, hdd⟩ := idealExtensionFromOpenToBModel k K D X W β hX hF J hJ V hVo _ hcI hcC
  obtain ⟨hJ', -, hmain, hopen, -, -⟩ := hdd dd₀ le_rfl
  have hJJ' := And.intro ((ChartProperties.idealSheafAxioms k).ops hJ.1 hJ'.1).1
    (((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hWv) hJ.1 hJ'.1 hJ.2).1 hJ'.2)
  obtain ⟨hcbI, -, -, -, hpre, -⟩ := closureIdealBlowupIsModel k K D X (normalizedBlowup W J) V hX hYA hVo _ hZ
  have hZv := ((ChartProperties.normalizedBlowupChartDescription k).var hYv hcbI).1
  have hZover := ((ChartProperties.normalizedBlowupChartDescription k).var hYv hcbI).2.1.1
  refine ⟨hZ, hcC, hinv, _, ⟨_, hJJ', rfl⟩, hopen, by rw [← hmain]; exact hbpg, ?_, ?_,
    minPair_fn_eq_min hWv hβ hp.1 hp'.1 hN⟩
  ·
    ext w
    constructor
    · rintro ⟨R'', hR'', hc⟩
      rw [hpre] at hR''
      obtain ⟨-, R, hR, hd⟩ := hR''
      exact ⟨R, hR, centre_of_dominates hc hd⟩
    · rintro ⟨R, hR, hc⟩
      obtain ⟨R'', ⟨hR'', hc''⟩, -⟩ := (modelProperties k).existsUnique_center (isModel_nbl_of_isFrameSupportedIdeal hWv hβ hJJ') w.2.1
      rw [← hmain] at hR''
      obtain ⟨R₁, hR₁, hd⟩ := hZover R'' hR''
      have he := (ChartProperties.valuationPointAxioms k).cen_uniq hYv hR₁ (hVo.1 hR) (centre_of_dominates hc'' hd) hc
      refine ⟨R'', ?_, hc''⟩
      rw [hpre]; exact ⟨hR'', R, hR, he ▸ hd⟩
  ·
    have hJ1' : IsFrameSupportedIdeal W β (addIdeal (mulIdeal p.J₁ p'.J₂) (mulIdeal p.J₂ p'.J₁)) := by
      have i1 := ((ChartProperties.idealSheafAxioms k).ops hp.1.1.1 hp'.1.2.1.1).1
      have i2 := ((ChartProperties.idealSheafAxioms k).ops hp.1.2.1.1 hp'.1.1.1).1
      have c1 := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hWv) hp.1.1.1 hp'.1.2.1.1 hp.1.1.2).1 hp'.1.2.1.2
      exact ⟨((ChartProperties.idealSheafAxioms k).ops i1 i2).2.1, ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hWv) i1 i2 c1).2.1⟩
    have hJ2' : IsFrameSupportedIdeal W β (mulIdeal p.J₂ p'.J₂) :=
      ⟨((ChartProperties.idealSheafAxioms k).ops hp.1.2.1.1 hp'.1.2.1.1).1,
        ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hWv) hp.1.2.1.1 hp'.1.2.1.1 hp.1.2.1.2).1 hp'.1.2.1.2⟩
    refine ⟨⟨hJ1', hJ2', hp.1.2.2⟩, fun R'' hR'' => ?_⟩
    have hR''pre := hR''
    rw [hpre] at hR''pre
    obtain ⟨hR''Y, R, hR, hd⟩ := hR''pre
    have hVv : IsNormalVariety V := (ChartProperties.normalVarietyProperties k).openVar K V (normalizedBlowup W J) hYv hVo ⟨R, hR⟩
    have hR''l : IsLocalSubalgebra R'' := Seeing.isLocalSubalgebra_of_mem_isVariety hZv hR''Y
    obtain ⟨R₀, hR₀, hd0⟩ := hVover R hR
    have hRl := Seeing.isLocalSubalgebra_of_mem_isVariety hYv (hVo.1 hR)
    obtain ⟨e₂, he₂⟩ := (hp.2 R hR).2
    obtain ⟨e₄, he₄⟩ := (hp'.2 R hR).2
    have he₂'' := pull_principal_of_dominates hWv p.J₂ hR₀ hRl hR''l hd0 hd he₂
    have he₄'' := pull_principal_of_dominates hWv p'.J₂ hR₀ hRl hR''l hd0 hd he₄
    have hops'' := (ChartProperties.idealSheafAxioms k).pull_ops (I := p.J₂) (J := p'.J₂) hWv hR''l ⟨R₀, hR₀, Seeing.dominates_trans hd hd0⟩
    refine ⟨?_, ⟨e₂ * e₄, by show pullback W (mulIdeal p.J₂ p'.J₂) R'' = _; rw [hops''.1]; exact mulIdeal_eq_spanIn_mul_of_principal he₂'' he₄''⟩⟩
    obtain ⟨g, hg⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hVv hcI).2.2.1 R'' hR''
    exact ⟨g, by
      show pullback W (addIdeal (mulIdeal p.J₁ p'.J₂) (mulIdeal p.J₂ p'.J₁)) R'' = _
      rw [pull_addIdeal_mulIdeal_eq hWv hVv hVover hR''l ⟨R, hR, hd⟩]; exact hg⟩

end Foliation.Curves.GlobalStep
