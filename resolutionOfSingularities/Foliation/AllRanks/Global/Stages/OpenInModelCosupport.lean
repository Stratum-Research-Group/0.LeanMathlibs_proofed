import Foliation.AllRanks.Global.Stages.OneStepAssembly
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField
import Foliation.Compat.Algebra.IdealSpanAndRadical
import Foliation.Compat.Algebra.IntegralClosureByValuations
import Foliation.Compat.Algebra.LocalizationAndDomination
import Foliation.Curves.GlobalStep.IdealClosureToModel

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra ChartGradings Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_spanIn_of_isUnitIn_mem {R : Subalgebra k K} {T : Set K} {f : K} (hU : IsUnitIn R f) (hf : f ∈ spanIn R T) :
    (1 : K) ∈ spanIn R T := by
  obtain ⟨-, hU0, hUi⟩ := hU
  have h := Submodule.smul_mem (Submodule.span R T) (⟨f⁻¹, hUi⟩ : R) hf
  have e : (⟨f⁻¹, hUi⟩ : R) • f = 1 := by
    rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hU0
  rw [e] at h
  exact h

theorem spanIn_subset_rad_of_forall_prime {R : Subalgebra k K} {S T : Set K} (hS : S ⊆ R) (hT : T ⊆ R)
    (h : ∀ P : Ideal R, P.IsPrime → (∃ t ∈ T, ∃ ht : t ∈ R, (⟨t, ht⟩ : R) ∉ P) →
      ∃ s ∈ S, ∃ hs : s ∈ R, (⟨s, hs⟩ : R) ∉ P) :
    spanIn R T ⊆ radical R (spanIn R S) := by
  rw [rad_spanIn]
  have hTr : T ⊆ radical R S := by
    intro t ht
    have hmem : (⟨t, hT ht⟩ : R) ∈ (idealSpan R S).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hP1, hP⟩
      by_contra htP
      obtain ⟨s, hs, hsR, hsP⟩ := h P hP ⟨t, ht, hT ht, htP⟩
      exact hsP (hP1 (Ideal.subset_span (show (⟨s, hsR⟩ : R) ∈ Subtype.val ⁻¹' S from hs)))
    exact (mem_rad_iff_mem_radical hS).2 hmem
  have h2 : spanIn R T ⊆ spanIn R (radical R S) := spanIn_subset_spanIn_of_le le_rfl (fun x hx => subset_spanIn R _ (hTr hx))
  rwa [spanIn_rad hS] at h2

end

theorem isCosupportedIn_pull_of_unit_off_centre {k K : Type u} [Field k] [Field K] [Algebra k K] [Desingularization.PerfectBaseField k]
    (X : Model k K) (hXv : IsNormalVariety X) (π : IdealSheaf k K) (hπ : IsCoherentIdeal X π) {Y W : Model k K}
    (hFW : (GradedVarietyWithBoundary.ofVariety X hXv π hπ).IsModel W) (hYW : IsOpenSubspace Y W) {c : IdealSheaf k K} (hc : IsCoherentIdeal Y c)
    (hoff : ∀ R ∈ Y, (∃ R₀ ∈ X, Dominates R R₀ ∧ (1 : K) ∈ π R₀) → (1 : K) ∈ c R) :
    IsCosupportedIn Y c (pullback X π) := by
  let F := GradedVarietyWithBoundary.ofVariety X hXv π hπ
  have hB : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hpQ : F.IsAdmissibleIdeal Y (pullback F.space F.π) := (modelProperties k).pullbackIsAdmissible K 0 F W Y π hFW hYW ((modelProperties k).isModel_self F).2
  have hvar := ((modelProperties k).isVariety_and_modif_of_isModel hFW).2.2.2.2.2
  intro R hR
  obtain ⟨A, hA, hRA, hAY⟩ := hYW.2 R hR
  obtain ⟨S, -, hSA, -, hSgen⟩ := hc A hA hAY
  obtain ⟨T, -, hTA, -, hTgen⟩ := hpQ.1 A hA hAY
  have hAR : A ≤ R := ChartGradings.le_of_mem_spec hRA
  have hTgen' : ∀ R' ∈ spec A, pullback X π R' = spanIn R' T := hTgen
  rw [hSgen R hRA, hTgen' R hRA]
  refine spanIn_subset_rad_of_forall_prime (fun x hx => hAR (hSA hx)) (fun x hx => hAR (hTA hx)) ?_
  rintro P hP ⟨t, ht, htR, htP⟩
  have hR'A : localizationAt R P ∈ spec A := hB.trans hRA ⟨P, hP, rfl⟩
  have hRR' : R ≤ localizationAt R P := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt R P
  have htU : IsUnitIn (localizationAt R P) t := isUnitIn_localizationAt (A := R) (b := ⟨t, htR⟩) htP
  have h1T : (1 : K) ∈ pullback X π (localizationAt R P) := by
    rw [hTgen' _ hR'A]
    exact one_mem_spanIn_of_isUnitIn_mem htU (subset_spanIn _ _ ht)
  have hX' : localizationAt R P ∈ X ∧ (1 : K) ∈ π (localizationAt R P) :=
    (hvar (localizationAt R P)).1 ⟨hYW.1 (hAY hR'A), h1T⟩
  have h1c : (1 : K) ∈ c (localizationAt R P) :=
    hoff _ (hAY hR'A) ⟨localizationAt R P, hX'.1, ⟨le_rfl, subset_rfl⟩, hX'.2⟩
  rw [hSgen _ hR'A] at h1c
  by_contra hno
  push Not at hno
  have hSN : S ⊆ nonUnits (localizationAt R P) := fun s hs =>
    IntegralClosureProperties.mem_nonUnits_localization_of_mem hP (hno s hs (hAR (hSA hs)))
  have hsub : spanIn (localizationAt R P) S ⊆ nonUnits (localizationAt R P) := by
    have := spanIn_subset_spanIn_of_le (A := localizationAt R P) le_rfl (T := S) (T' := nonUnits (localizationAt R P))
      (fun x hx => subset_spanIn _ _ (hSN hx))
    rwa [hB.nonU_add (Localizations.isLocalSubalgebra_localizationAt hP)] at this
  have hN1 := hsub h1c
  exact hN1.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem exists_isNormalizedBlowupModel_nbl_of_cosupport {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k]
    (X : Model k K) (π : IdealSheaf k K) (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (W V : Model k K)
    (hW : Statement.RationalCharts.IsNormalizedBlowupModel X π W) (hVW : IsOpenSubspace V W) (c : IdealSheaf k K) (hc : IsCoherentIdeal V c)
    (hcos : (∀ R ∈ V, (∃ R₀ ∈ X, Dominates R R₀ ∧ (1 : K) ∈ π R₀) → (1 : K) ∈ c R)) :
    ∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ IsOpenSubspace (normalizedBlowup V c) W' := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  let F := GradedVarietyWithBoundary.ofVariety X hXv π hπ
  have hps : ∀ R ∈ X, pullback X π R = π R := fun R hR => (ChartProperties.idealSheafAxioms k).pull_self hXv hπ hR
  have hXo : IsOpenSubspace X X := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  obtain ⟨J, hJ, hJc, rfl, hprinc⟩ := hW
  have hFW : F.IsModel (normalizedBlowup X J) :=
    ⟨J, ⟨hJ, trivialGrading_isInvariantIdeal hJ, fun R hR => by
      rw [show F.space = X from rfl, show F.π = π from rfl, hps R hR]; exact hJc R hR⟩, rfl⟩
  have hc2 : IsCosupportedIn V c (pullback X π) := isCosupportedIn_pull_of_unit_off_centre X hXv π hπ hFW hVW hc hcos
  have hvar := (modelProperties k).isVariety_and_modif_of_isModel hFW
  have hWv : IsNormalVariety (normalizedBlowup X J) := hvar.1
  have hcbar : F.IsAdmissibleIdeal (normalizedBlowup X J) (extendByClosure V c) ∧ ∀ R ∈ V, extendByClosure V c R = c R := by
    rcases V.eq_empty_or_nonempty with hV | hV
    · subst hV
      have hI : IsCoherentIdeal (normalizedBlowup X J) (extendByClosure ∅ c) := by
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
        · rintro y ⟨R₀, hR₀, hd, hy⟩; exact hd.1 (subset_of_isIdealSheaf hXo hπ hR₀ hy)
        · exact R.zero_mem
        · intro a b _ _ ha hb; exact R.add_mem ha hb
        · intro r a _ ha; rw [Subalgebra.smul_def]; exact R.mul_mem r.2 ha
      exact ⟨hfR, 1, by rw [pow_one]; unfold spanIn; exact Submodule.subset_span ⟨hfR, fun R' h => by simp at h⟩⟩
    · exact admissibleIdealExtendsByClosure k K 0 F (normalizedBlowup X J) V c hFW hVW hV
        (fun R hR => let ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR; ⟨A, hA, trivialGrading_inv A, hRA, hAV⟩)
        ⟨hc, trivialGrading_isInvariantIdeal hc, hc2⟩
  obtain ⟨⟨hcI, -, hcC⟩, hceq⟩ := hcbar
  obtain ⟨J', ⟨hJ'I, -, hJ'C⟩, hJ'eq⟩ := (modelProperties k).isModel_normalizedBlowup hFW ⟨hcI, trivialGrading_isInvariantIdeal hcI, hcC⟩
  have hres := (ChartProperties.normalizedBlowupChartDescription k).res hWv hcI hVW
  have hcong : normalizedBlowup V c = normalizedBlowup V (extendByClosure V c) := (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => (hceq R hR).symm)
  have hW''v : IsNormalVariety (normalizedBlowup (normalizedBlowup X J) (extendByClosure V c)) := ((ChartProperties.normalizedBlowupChartDescription k).var hWv hcI).1
  refine ⟨normalizedBlowup (normalizedBlowup X J) (extendByClosure V c), ?_, ?_⟩
  · refine ⟨J', hJ'I, fun R hR => by
      have := hJ'C R hR; rwa [show F.space = X from rfl, show F.π = π from rfl, hps R hR] at this, hJ'eq, ?_⟩
    intro R'' hR''
    have hR''0 := hR''
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hR''0
    obtain ⟨g, hg0, hg⟩ := hprinc R hR
    refine ⟨g, hg0, ?_⟩
    have hloc : IsLocalSubalgebra R'' := by
      obtain ⟨A, -, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW''v hR''
      exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1
    have hover : LiesOver (normalizedBlowup X J) X := hvar.2.2.1.1
    rw [← (ChartProperties.idealSheafAxioms k).pull_pull hXv hWv hover hloc ⟨R, hR, hdom⟩, (ChartProperties.idealSheafAxioms k).pull_at hWv hR hloc hdom, hg,
      spanIn_over_larger_of_spanIn hdom.1]
  · rw [hcong]; exact hres.2

theorem normalizedBlowupOpenInModel_holds : NormalizedBlowupOpenInModel.{u} := by
  intro k K₀ _ _ _ _ h0 X π hXv hπ Y W hW hYW c hc hoff
  exact exists_isNormalizedBlowupModel_nbl_of_cosupport X π hXv hπ W Y hW hYW c hc hoff

end Foliation.AllRanks.Global.Stages

end
