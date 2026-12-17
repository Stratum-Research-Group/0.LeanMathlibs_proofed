import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDensePreimage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.preimage_nowhereDense_of_isNormalizedBlowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.PreimageNowhereDenseUnderNormalizedBlowup.{u} := by
  intro X Y₁ _ π₁ I Z hred hZc hZnd hIZ hNBl
  obtain ⟨V, hViso, -, hVpre, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hNBl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense I (hZnd.mono hIZ))
  have : IsIso (π₁ ∣_ V) := hViso
  have hc : IsClosed {y : Y₁ | π₁ y ∈ Z} := hZc.preimage π₁.continuous
  rw [hc.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hPne : (interior {y : Y₁ | π₁ y ∈ Z} ∩ (π₁ ⁻¹ᵁ V : Set Y₁)).Nonempty :=
    hVpre.inter_open_nonempty _ isOpen_interior ⟨y, hy⟩
  have himo : IsOpen (π₁ '' (interior {y : Y₁ | π₁ y ∈ Z} ∩ (π₁ ⁻¹ᵁ V : Set Y₁))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict π₁ V (isOpen_interior.inter (π₁ ⁻¹ᵁ V).2) Set.inter_subset_right
  have hsub : π₁ '' (interior {y : Y₁ | π₁ y ∈ Z} ∩ (π₁ ⁻¹ᵁ V : Set Y₁)) ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩
    exact (interior_subset hx.1 : x ∈ {y : Y₁ | π₁ y ∈ Z})
  have hint := interior_maximal hsub himo
  rw [hZc.isNowhereDense_iff] at hZnd
  obtain ⟨x, hx⟩ := hPne
  have hmem := hint ⟨x, hx, rfl⟩
  rw [hZnd] at hmem
  exact hmem

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDensePreimage
