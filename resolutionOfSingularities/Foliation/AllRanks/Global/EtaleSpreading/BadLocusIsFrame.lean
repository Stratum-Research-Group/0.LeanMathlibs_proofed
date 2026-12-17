import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNbhdStatements
import Foliation.Curves.GlobalStep.LocalStructureBadIdeal
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.AllRanks.Local.Uniformization.NormalisationLocalisation

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem over_of_isNormalizedBlowupModel [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) {W : Model k K} (hW : IsNormalizedBlowupModel X π W) : LiesOver W X := by
  obtain ⟨J, hJ, -, rfl, -⟩ := hW
  exact ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ).2.1.1

theorem overCentre_of_le [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {W : Model k K} (hW : IsNormalVariety W)
    (hWX : LiesOver W X) {R R' : Subalgebra k K} (hR : R ∈ W) (hR' : R' ∈ W) (hle : R ≤ R')
    (h : (1 : K) ∉ pullback X π R') : (1 : K) ∉ pullback X π R := by
  intro h1
  have hP : IsCoherentIdeal W (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hX (Seeing.isOpenIn_self hW) hWX hπ).1
  apply h
  rw [(ChartProperties.idealSheafAxioms k).gen hW hP hR hR' hle]
  exact Submodule.subset_span h1

theorem toE_le_onor_generic (ff : FrameData K F X π) : Statement.mapToExtension K ff.ξ ≤ kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree :=
  Local.Uniformization.le_onor K _ (fun z hz => by obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hz; exact c.2) _ _

theorem generic_overCentre_of_data (ff : FrameData K F X π) (hr : ff.numEquations ≠ 0) : (1 : K) ∉ pullback X π ff.ξ := by
  intro h1
  rw [ff.hfπ] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨⟨hwd, -⟩, a, ha, hv3⟩ := ff.isStronglyVeryGood_atCenter
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree)
  obtain ⟨hreg, nb, hnb, e, nl, hspan, -⟩ := hwd.2.2.2 M hM
  obtain ⟨w, hw, -, hfw⟩ := hv3 M hM
  haveI := hreg
  have hOL : kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree ≤ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree) M :=
    fun x hx => Algebra.subset_adjoin ⟨⟨x, hx⟩, 1, fun h1 => hM.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
  have hcL : ((c : K) : E) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree) M :=
    hOL (toE_le_onor_generic ff (Subalgebra.mem_map.mpr ⟨c, c.2, rfl⟩))
  have hcE : ((c : K) : E) * ((ff.fπ : K) : E) = 1 := by
    have h2 := congrArg (fun x : K => (x : E)) hc
    simp only [Subalgebra.smul_def] at h2
    exact_mod_cast h2
  have heq : (⟨((c : K) : E), hcL⟩ * ⟨w, hw⟩ : Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree) M) *
      ∏ i, nb i ^ a i = 1 := by
    apply Subtype.ext
    push_cast
    simp only [hnb]
    rw [← hcE, hfw]
    ring
  have hPu : IsUnit (∏ i, nb i ^ a i) := isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact heq⟩
  let i0 : Fin ff.numEquations := ⟨0, Nat.pos_of_ne_zero hr⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)] at hPu
  have hu : IsUnit (nb i0) := (isUnit_pow_iff (ha i0).ne').mp (isUnit_of_mul_isUnit_left hPu)
  have hmem : nb i0 ∈ IsLocalRing.maximalIdeal (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K ff.ξ) ff.roots ff.rootDegree) M) := by
    rw [← hspan]; exact Ideal.subset_span (Or.inl ⟨i0, rfl⟩)
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu

variable (K F X π)

theorem badLocusClosedInCentre : BoundaryLocusIsFrame K F X π := by
  intro hS ff
  haveI : IsAlgClosed k := hS.1
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hWX : LiesOver ff.model X := over_of_isNormalizedBlowupModel hX ff.isNormalizedBlowupModel
  have hP : IsCoherentIdeal ff.model (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hX (Seeing.isOpenIn_self hW) hWX hπ).1
  have hBZ : ∀ R ∈ ff.residualLocus, (1 : K) ∉ pullback X π R := by
    intro R hR
    by_cases h0 : ff.numEquations = 0
    · intro h1
      have hRV : R ∈ ff.Vξ := by rw [ff.adaptedNbhd_eq_of_numEquations_eq_zero h0]; exact ⟨hR.1.1, h1⟩
      exact hR.2 hRV
    · exact overCentre_of_le hX hπ hW hWX hR.1.1 ff.hξ hR.1.2 (generic_overCentre_of_data ff h0)
  have hV'o : IsOpenSubspace {R | R ∈ ff.model ∧ (R ∈ ff.Vξ ∨ ¬ R ≤ ff.ξ)} ff.model := by
    refine ⟨fun R hR => hR.1, ?_⟩
    rintro R ⟨hRW, hRV | hRξ⟩
    · obtain ⟨A, hA, hRA, hAV⟩ := ff.isOpenIn_adaptedNbhd.2 R hRV
      exact ⟨A, hA, hRA, fun R' hR' => ⟨ff.isOpenIn_adaptedNbhd.1 (hAV hR'), Or.inl (hAV hR')⟩⟩
    · have htop : ff.ξ ≠ ⊤ := by
        intro h; apply hRξ; rw [h]; exact le_top
      obtain ⟨-, hop⟩ := (ChartProperties.idealSheafAxioms k).closure hW ff.hξ htop
      obtain ⟨A, hA, hRA, hAV⟩ := hop.2 R ⟨hRW, hRξ⟩
      exact ⟨A, hA, hRA, fun R' hR' => ⟨(hAV hR').1, Or.inr (hAV hR').2⟩⟩
  have hne : ({R | R ∈ ff.model ∧ (R ∈ ff.Vξ ∨ ¬ R ≤ ff.ξ)} : Model k K).Nonempty :=
    ⟨ff.ξ, ff.hξ, Or.inl ff.mem_adaptedNbhd⟩
  obtain ⟨hI, hI1, -⟩ := (ChartProperties.idealSheafAxioms k).compl hW hV'o hne
  have hβ : ff.β = fun R => {f | f ∈ R ∧ ∀ R' ∈ ff.model, R ≤ R' →
      R' ∉ ({R | R ∈ ff.model ∧ (R ∈ ff.Vξ ∨ ¬ R ≤ ff.ξ)} : Model k K) → f ∈ nonUnits R'} := by
    funext R; ext f
    simp only [FrameData.β, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hf, h⟩
      refine ⟨hf, fun R' hR' hRR' hn => h R' hR' hRR' ?_ ?_⟩
      · by_contra hc; exact hn ⟨hR', Or.inr hc⟩
      · intro hc; exact hn ⟨hR', Or.inl hc⟩
    · rintro ⟨hf, h⟩
      refine ⟨hf, fun R' hR' hRR' h1 h2 => h R' hR' hRR' ?_⟩
      rintro ⟨-, h3 | h3⟩
      · exact h2 h3
      · exact h3 h1
  have hβI : IsCoherentIdeal ff.model ff.β := by rw [hβ]; exact hI
  have hβ1 : ∀ R ∈ ff.model, (1 : K) ∈ ff.β R ↔ (R ∈ ff.model ∧ (R ∈ ff.Vξ ∨ ¬ R ≤ ff.ξ)) := by
    rw [hβ]; exact hI1
  refine ⟨fun R h => h.1, fun h => h.2 ff.mem_adaptedNbhd, hBZ, ?_, ?_⟩
  · intro R hR
    constructor
    · intro hB h1
      rcases ((hβ1 R hR).1 h1).2 with h3 | h3
      · exact hB.2 h3
      · exact h3 hB.1.2
    · intro h1
      by_contra hB
      apply h1
      rw [hβ1 R hR]
      refine ⟨hR, ?_⟩
      by_contra hc
      push_neg at hc
      exact hB ⟨⟨hR, hc.2⟩, hc.1⟩
  · intro _
    refine ⟨ff.isNormalizedBlowupModel, hW, hβI, ?_, ?_⟩
    · intro R hR f hf
      have hfR : f ∈ R := Seeing.isCoherentIdeal_subset hW hP hR hf
      refine ⟨hfR, 1, ?_⟩
      rw [pow_one]
      refine Submodule.subset_span (show f ∈ ff.β R from
        ⟨hfR, fun R' hR' hRR' h1 h2 => ⟨hRR' hfR, fun hu => ?_⟩⟩)
      have hB' : R' ∈ ff.residualLocus := ⟨⟨hR', h1⟩, h2⟩
      apply hBZ R' hB'
      have hf' : f ∈ pullback X π R' := by
        rw [(ChartProperties.idealSheafAxioms k).gen hW hP hR hR' hRR']; exact Submodule.subset_span hf
      exact one_mem_of_mem_of_isUnitIn (Seeing.spanIn_isCoherentIdeal_eq hW hP hR') hf' hu
    · intro R hR
      have hsp : spanIn R (ff.β R) = ff.β R := Seeing.spanIn_isCoherentIdeal_eq hW hβI hR
      ext f; constructor
      · rintro ⟨hfR, n, hn⟩
        rw [hsp] at hn
        refine ⟨hfR, fun R' hR' hRR' h1 h2 => ?_⟩
        have h3 := hn.2 R' hR' hRR' h1 h2
        exact ⟨hRR' hfR, fun hu => h3.2 (Curves.GlobalStep.isUnitIn_pow hu n)⟩
      · intro hf
        exact ⟨hf.1, 1, by rw [pow_one, hsp]; exact hf⟩

end Foliation.AllRanks.Global.EtaleSpreading
