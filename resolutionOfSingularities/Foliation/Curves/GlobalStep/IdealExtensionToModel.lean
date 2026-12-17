import Foliation.Curves.GlobalStep.FrameTubeStatements
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField
import Foliation.Curves.GlobalStep.IdealClosureToModel

namespace Foliation.Curves.GlobalStep.IdealExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isOpenIn_self {W : Model k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => (ChartProperties.normalVarietyProperties k).pt hW hR⟩

theorem isLocalSubalgebra_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hR
  exact ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1

theorem powIdeal_eq_spanIn_pow {I : IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : I R = spanIn R {g}) (n : ℕ) :
    powIdeal I n R = spanIn R {g ^ n} := by
  unfold powIdeal
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq]
  congr 1
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem nbl_eq_self_of_principal {Z : Model k K} (hZ : IsNormalVariety Z) {Q : IdealSheaf k K} (hQ : IsCoherentIdeal Z Q)
    (hp : ∀ R ∈ Z, IsPrincipalAt Q R) : normalizedBlowup Z Q = Z := by
  have hv := (ChartProperties.normalizedBlowupChartDescription k).var hZ hQ
  refine (ChartProperties.normalVarietyProperties k).eq_of_over hv.1 hZ hv.2.1.1 ?_
  intro R hR
  exact ⟨R, ((ChartProperties.normalizedBlowupChartDescription k).of_princ hZ hQ hR).2 (hp R hR), le_rfl, subset_rfl⟩

theorem inorm_congr {W : Model k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

end

end Foliation.Curves.GlobalStep.IdealExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep IdealExtension

universe u

theorem idealExtensionFromOpenToBModel : IdealExtensionFromOpenToBModel.{u} := by
  intro k K _ _ _ _ D X W β hX hF J hJ V hV c hc hcc
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hWm, hβI, -, -⟩ := hF
  have hWv : IsNormalVariety W := by
    obtain ⟨J0, hJ0, -, rfl, -⟩ := hWm
    exact ((ChartProperties.normalizedBlowupChartDescription k).var hX.1 hJ0).1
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
  refine ⟨d₀, fun dd hdd => ?_⟩
  obtain ⟨hpull, hnbl⟩ := hd₀ dd hdd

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
  refine ⟨⟨hJ'I, hJ'C⟩, hpull, hmain, ?_, hnorm, ?_⟩
  · rw [← hmain, (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => (hceq R hR).symm)]
    exact ((ChartProperties.normalizedBlowupChartDescription k).res hYv hcbI hV).2
  · intro w hw
    rw [hnorm w, mul_comm, inorm_congr (fun R hR => (hceq R hR).symm),
      (ChartProperties.valuationPointAxioms k).norm_res hYv hV.1 hw]

end Foliation.Curves.GlobalStep
