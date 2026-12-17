import Foliation.AllRanks.Global.LocalGoodness.FrameChangeSupports
import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas
import Foliation.Curves.GlobalStep.ColonIdeals

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem not_isOverResidualLocus_of_one_mem_pull (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π) (hS : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} (hV : ff.IsFrameOpen V) {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ pullback X π R) :
    ¬ ff.IsOverResidualLocus R := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨W', hW'1, hW'2⟩ := hV
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · obtain ⟨-, hO⟩ := hW'2 hB
    have hRW : R ∈ ff.model := ff.isOpenIn_adaptedNbhd.1 (hO.1 hR)
    intro hOv; apply hOv
    apply Submodule.subset_span
    refine ⟨R, hRW, ⟨le_rfl, subset_rfl⟩, one_mem _, fun R' hR'W _ hξ hV' => ?_⟩
    have hmem : R' ∈ ff.residualLocus := ⟨⟨hR'W, hξ⟩, hV'⟩
    rw [hB] at hmem; exact absurd hmem (Set.notMem_empty _)
  · obtain ⟨hBM, hO, -⟩ := hW'1 hB
    have hW'var := (Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hBM).1
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW'var (hO.1 hR)
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_isFrameBlowupModel hBM (hO.1 hR)
    intro hOv
    have hβ : (1 : K) ∉ ff.β R₀ := fun h => hOv (Submodule.subset_span ⟨R₀, hR₀, hd, h⟩)
    have hR₀B : R₀ ∈ ff.residualLocus := ((h1a hS ff).2.2.2.1 R₀ hR₀).2 hβ
    have hZ : (1 : K) ∉ pullback X π R₀ := (h1a hS ff).2.2.1 R₀ hR₀B
    obtain ⟨J', -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
    have hR₀' := hR₀
    rw [hWeq] at hR₀'
    obtain ⟨R₀X, hR₀X, -, -, -, -, -, -, hdX⟩ := hR₀'
    have hXvar : IsNormalVariety X := hS.2.2.2.2.1
    have hR₀l : IsLocalSubalgebra R₀ := Seeing.isLocalSubalgebra_of_mem_isVariety ff.isNormalVariety hR₀
    rw [Seeing.pull_eq_spanIn_of_dominates hXvar π hR₀X hR₀l hRl hdX hd] at h1
    apply hZ
    by_contra hno
    have hsub : pullback X π R₀ ⊆ nonUnits R := by
      intro f hf
      have hfR₀ : f ∈ R₀ := pull_subset_of_dominates' hXvar hS.2.2.2.2.2.2.1 hR₀X hR₀l hdX hf
      refine hd.2 ⟨hfR₀, fun hu => hno ?_⟩
      obtain ⟨-, hu0, hui⟩ := hu
      have h2 := Submodule.smul_mem (Submodule.span R₀ {g | ∃ R' ∈ X, Dominates R₀ R' ∧ g ∈ π R'})
        (⟨f⁻¹, hui⟩ : R₀) hf
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      have h3 : ((⟨f⁻¹, hui⟩ : R₀) : K) * f = 1 := inv_mul_cancel₀ hu0
      rw [h3] at h2
      exact h2
    exact one_not_mem_nonUnits R (spanIn_subset_nonUnits hRl hsub h1)

theorem trivialisedAffine_kummerData_of_zeroLoci (h5 : EtaleSpreading.AdaptedNbhdBoundaryDecomposition K F X π) (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π) :
    TrivializedAffineKummerData K F X π := by
  intro hS ff V La A h hL htr
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hc := Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart (K := K) htr.1
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hc.2.1, hc.2.2.2, hc.1, hc.2.2.1, ff.rootDegree_pos, fun a => (hL.2 a).2.2,
    fun i => ⟨(ff.equations i).2, fun h0 => ff.equations_ne_zero i (Subtype.ext h0)⟩,
    fun a => ⟨(h a).2, fun h0 => (htr.2.2 a).1 (Subtype.ext h0)⟩, ?_⟩
  intro p hp hnot
  obtain ⟨c, hcP, hcp⟩ : ∃ c : Statement.mapToExtension K A, (c : E) ∈ piGens K X π A ∧ c ∉ p := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    apply hnot
    rw [InvariantIdeals.boundaryIdeal, Ideal.span_le]
    intro c hc
    exact hno c hc
  obtain ⟨f, hfA, hfpull, hcf⟩ := hcP
  let φ : A →+* Statement.mapToExtension K A := (Subalgebra.equivMapOfInjective A K.val Subtype.val_injective).toRingEquiv.toRingHom
  have hφ : ∀ a : A, ((φ a : Statement.mapToExtension K A) : E) = ((a : K) : E) := fun a => rfl
  let p₀ : Ideal A := p.comap φ
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime φ p
  have hRA : Desingularization.LogRegularModels.localizationAt A p₀ ∈ spec A := ⟨p₀, hp₀, rfl⟩
  have hRV : Desingularization.LogRegularModels.localizationAt A p₀ ∈ V := htr.2.1 hRA
  have hfp₀ : (⟨f, hfA⟩ : A) ∉ p₀ := by
    intro hm
    apply hcp
    have : φ ⟨f, hfA⟩ = c := Subtype.ext (by rw [hφ]; exact hcf.symm)
    rw [← this]
    exact hm
  have hf0 : f ≠ 0 := by
    rintro rfl
    apply hcp
    have : c = 0 := Subtype.ext (by rw [hcf]; rfl)
    rw [this]
    exact zero_mem p
  have hfinv : f⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A p₀ := Algebra.subset_adjoin (Or.inr ⟨⟨f, hfA⟩, hfp₀, rfl⟩)
  have h1 : (1 : K) ∈ pullback X π (Desingularization.LogRegularModels.localizationAt A p₀) := by
    have hf := hfpull _ hRA
    have h2 := Submodule.smul_mem
      (Submodule.span (Desingularization.LogRegularModels.localizationAt A p₀) {g | ∃ R' ∈ X, Dominates (Desingularization.LogRegularModels.localizationAt A p₀) R' ∧ g ∈ π R'})
      (⟨f⁻¹, hfinv⟩ : Desingularization.LogRegularModels.localizationAt A p₀) hf
    rw [Subalgebra.smul_def, smul_eq_mul] at h2
    have h3 : ((⟨f⁻¹, hfinv⟩ : Desingularization.LogRegularModels.localizationAt A p₀) : K) * f = 1 := inv_mul_cancel₀ hf0
    rw [h3] at h2
    exact h2
  have hnB := not_isOverResidualLocus_of_one_mem_pull h1a hS ff hL.1 hRV h1
  have hle : (Desingularization.LogRegularModels.localizationAt A p₀).map K.val ≤ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p := by
    rw [Desingularization.LogRegularModels.localizationAt, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx | ⟨b, hb, rfl⟩, rfl⟩
    · apply Algebra.subset_adjoin
      refine ⟨⟨(x : E), Subalgebra.mem_map.2 ⟨x, hx, rfl⟩⟩, 1, fun h1p => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1p), ?_⟩
      simp
    · apply Algebra.subset_adjoin
      refine ⟨1, φ b, hb, ?_⟩
      simp [hφ]
  have htrans : ∀ g : K, g ∈ Desingularization.LogRegularModels.localizationAt A p₀ → (g : E) ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p :=
    fun g hg => hle (Subalgebra.mem_map.2 ⟨g, hg, rfl⟩)
  have hunit : ∀ g : K, IsUnitIn (Desingularization.LogRegularModels.localizationAt A p₀) g →
      (g : E) ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p ∧ (g : E)⁻¹ ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p := by
    intro g hg
    refine ⟨htrans g hg.1, ?_⟩
    have := htrans g⁻¹ hg.2.2
    simpa using this
  have hRξ : Desingularization.LogRegularModels.localizationAt A p₀ ∈ ff.Vξ := by
    obtain ⟨W', hw1, hw2⟩ := hL.1
    rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
    · exact (hw2 hB).2.1 hRV
    · exact (hw1 hB).2.2 _ hRV hnB
  obtain ⟨hZ, hG⟩ := h5 hS ff.toStrongVGPoint ff.Vξ (EtaleSpreading.frame_isAdaptedNbhd ff)
  dsimp only [FrameData.toStrongVGPoint] at hZ hG
  refine ⟨fun i => hunit _ ?_, fun a => hunit _ ?_⟩
  · refine isUnitIn_of_mem_of_not_nonUnits ((hG i).1 _ hRξ) (fun hn => ?_)
    exact ((hZ _ hRξ).2 ⟨i, hn⟩) h1
  · have hDz := (hL.2 a).2.1 _ hRV hnB
    have heq := (htr.2.2 a).2 _ hRA
    have := GluingBlowupData.isUnitIn_div_of_spanIn_eq (one_ne_zero) (heq.symm.trans hDz)
    simpa using this

end Foliation.AllRanks.Global.LocalGoodness

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem trivializedAffineKummerData_of_zeroLoci (h5 : EtaleSpreading.AdaptedNbhdBoundaryDecomposition K F X π) (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π) :
    TrivializedAffineKummerData K F X π :=
  trivialisedAffine_kummerData_of_zeroLoci h5 h1a

theorem frameChange_isListedPiece (h5 : EtaleSpreading.AdaptedNbhdBoundaryDecomposition K F X π) (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (hg1 : GoodStarFinerCover K F X π) : ListedPieceChangeOfFrame K F X π :=
  frameChange_isListedPiece_of_units (trivializedAffineKummerData_of_zeroLoci h5 h1a) (frameChangeUnitsOffResidualLocus h5 h1a) hL0a hg1

end Foliation.AllRanks.Global.LocalGoodness
