import Desingularization.SemistableReduction.SeriesFamilies.ResidueImage
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : Desingularization.LogRegularModels.Model k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

noncomputable def inducedPresentation (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (i : {i : m.ι // m.A i ≤ ξ}) : LocalPresentation k K' := (hex i).choose

lemma induces_inducedPresentation (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (i : {i : m.ι // m.A i ≤ ξ}) : Induces ξ ρ (m.p i.1) (inducedPresentation m hex i) := (hex i).choose_spec

lemma inducedPresentation_preservesCoeffs (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') (i : {i : m.ι // m.A i ≤ ξ}) :
    PreservesCoeffs (inducedPresentation m hex i).τ (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨hsp, -, -, -⟩ := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hk := hK.kalg (m.chart i.1).2.2.1
  have hres := hI.res ξ ρ (m.p i.1) (inducedPresentation m hex i) (m.A i.1) i.2 (induces_inducedPresentation m hex i) hk.1 hk.2
  exact hK.mapsCoeffsInto_normalization (inducedPresentation m hex i).τ (isDeformation_expand _) (residueImage_fg ρ i.2 (m.chart i.1).1.1) (spansFractionField_residueImage hB hρ hsp)
    (fun f hf d => residueImage_le_normalize ρ _ (hres.2 f hf d))

lemma normalize_residueImage_isChart_and_subset (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') (i : {i : m.ι // m.A i ≤ ξ}) :
    Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) ∧ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) ⊆ restrictSpace X ρ ∧
    (inducedPresentation m hex i).IsAlgebraicOn (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) ∧ (inducedPresentation m hex i).IsGroupLaw := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨hsp, hch, hiff, -⟩ := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hk := hK.kalg (m.chart i.1).2.2.1
  have hres := hI.res ξ ρ (m.p i.1) (inducedPresentation m hex i) (m.A i.1) i.2 (induces_inducedPresentation m hex i) hk.1 hk.2
  have hkeep := inducedPresentation_preservesCoeffs hB hK hI hRB hX hξ hρ m hex i
  refine ⟨hch, fun R' hR' => ((hiff R').1 hR').1, ?_,
    hI.grp ξ ρ _ _ hρ.1 (induces_inducedPresentation m hex i) (m.chart i.1).2.2.2⟩
  exact hAlg (m.A i.1) (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) (ρ.comp (Subalgebra.inclusion i.2)) (m.p i.1)
    (inducedPresentation m hex i) (Empty.elim : Empty → K') (m.chart i.1).2.2.1 hch
    (fun a => residueImage_le_normalize ρ _ (mem_residueImage.2 ⟨Subalgebra.inclusion i.2 a, a.2, rfl⟩)) hres.1
    (fun a => a.elim) (adjoin_range_residueMap_eq_top hB hρ i.2 hsp) hkeep

lemma exists_mem_spec_normalize_residueImage (hB : SubalgebraSpectrumProperties k) (hRB : NormalizedClosureProperties k) (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ)
    (m : PresentationFamily X) :
    ∀ R' ∈ restrictSpace X ρ, ∃ i : {i : m.ι // m.A i ≤ ξ}, R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  intro R' hR'
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨i, hi⟩ := m.cover R hBel.1
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hi).trans hBel.2.1
  exact ⟨⟨i, hle⟩, ((h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle).2.2.1 R').2 ⟨hR', R, hi, hBel⟩⟩

lemma inducedPresentation_compatible_on_overlap (hB : SubalgebraSpectrumProperties k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X)
    (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') :
    ∀ i l : {i : m.ι // m.A i ≤ ξ}, ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) ∩
      Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A l.1))), (inducedPresentation m hex i).T = (inducedPresentation m hex l).T ∧
      ∃ c, IsReparametrization R' c ∧ ∀ f, (inducedPresentation m hex l).τ f = subst c ((inducedPresentation m hex i).τ f) := by
  obtain ⟨-, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  rintro i l R' ⟨h1, h2⟩
  have hc1 := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hc2 := h4 (m.A l.1) (m.chart l.1).1 (m.chart l.1).2.1 l.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc1.2.2.1 R').1 h1
  obtain ⟨-, R2, hR2, hB2⟩ := (hc2.2.2.1 R').1 h2
  have hloc : IsLocalSubalgebra R' := (hB.pt ⟨_, hc1.2.1, h1⟩).1
  obtain rfl := huniq R' R1 R2 hloc hB1 hB2
  obtain ⟨hT, c, hc, hf⟩ := m.compat i.1 l.1 R1 ⟨hR1, hR2⟩
  refine ⟨?_, (hI.rep ξ ρ (m.p i.1) (inducedPresentation m hex i) (m.p l.1) (inducedPresentation m hex l) R1 R' hρ.1 hB1.2.1 hB1.2.2.1
    (induces_inducedPresentation m hex i) (induces_inducedPresentation m hex l)).1 ⟨c, hc, hf⟩⟩
  obtain ⟨-, -, ⟨hT1, e1⟩, -⟩ := induces_inducedPresentation m hex i
  obtain ⟨-, -, ⟨hT2, e2⟩, -⟩ := induces_inducedPresentation m hex l
  rw [e1, e2]
  congr 1
  exact Subtype.ext hT

noncomputable def restrictFamily (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ) :
    PresentationFamily V' where
  ι := {i : m.ι // m.A i ≤ ξ}
  fin := by have := m.fin; infer_instance
  A i := Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))
  p := inducedPresentation m hex
  chart i := by rw [hV']; exact normalize_residueImage_isChart_and_subset hB hK hAlg hI hRB hX hξ hρ m hex i
  cover := by rw [hV']; exact exists_mem_spec_normalize_residueImage hB hRB hX hξ hρ m
  compat := inducedPresentation_compatible_on_overlap hB hI hRB hX hξ hρ m hex

end Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies
