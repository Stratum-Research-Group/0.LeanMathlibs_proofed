import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueImagePresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

noncomputable def restrictPres (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p')
    (i : {i : m.ι // m.A i ≤ ξ}) : LocalPresentation k K' := (hex i).choose

lemma inducesPresentation_restrictPres (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p')
    (i : {i : m.ι // m.A i ≤ ξ}) : InducesPresentation ξ ρ (m.p i.1) (restrictPres m hex i) :=
  (hex i).choose_spec

lemma preserves_restrictPres_normalization (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (i : {i : m.ι // m.A i ≤ ξ}) :
    Preserves (restrictPres m hex i).τ (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨hsp, -, -, -⟩ := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hk := hK.kalg (m.chart i.1).2.2.1
  have hres := hI.res ξ ρ (m.p i.1) (restrictPres m hex i) (m.A i.1) i.2 (inducesPresentation_restrictPres m hex i) hk.1 hk.2
  exact hK.mapsCoeffsInto_normalization (restrictPres m hex i).τ (isConstantCoeffSection_expansion _) (residueImage_fg ρ i.2 (m.chart i.1).1.1)
    (isFractionSubalgebra_residueImage hB hρ hsp) (fun f hf d => residueImage_le_normalization ρ _ (hres.2 f hf d))

lemma isAffineChart_normalization_residueImage (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (i : {i : m.ι // m.A i ≤ ξ}) :
    GlobalPresentations.IsAffineChart (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ∧ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ⊆ restrictSpace X ρ ∧
    (restrictPres m hex i).IsAdaptedToChart (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ∧ (restrictPres m hex i).IsGroupLaw := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨hsp, hch, hiff, -⟩ := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hk := hK.kalg (m.chart i.1).2.2.1
  have hres := hI.res ξ ρ (m.p i.1) (restrictPres m hex i) (m.A i.1) i.2 (inducesPresentation_restrictPres m hex i) hk.1 hk.2
  have hkeep := preserves_restrictPres_normalization hB hK hI hRB hX hξ hρ m hex i
  refine ⟨hch, fun R' hR' => ((hiff R').1 hR').1, ?_,
    hI.grp ξ ρ _ _ hρ.1 (inducesPresentation_restrictPres m hex i) (m.chart i.1).2.2.2⟩
  exact hAlg (m.A i.1) (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) (ρ.comp (Subalgebra.inclusion i.2)) (m.p i.1)
    (restrictPres m hex i) (Empty.elim : Empty → K') (m.chart i.1).2.2.1 hch
    (fun a => residueImage_le_normalization ρ _ (mem_residueImage.2 ⟨Subalgebra.inclusion i.2 a, a.2, rfl⟩)) hres.1
    (fun a => a.elim) (adjoin_range_comp_inclusion_eq_top hB hρ i.2 hsp) hkeep

lemma exists_mem_spec_normalization_residueImage (hB : SubalgebraSpecProperties k) (hRB : ClosureNormalizationProperties k) (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ)
    (m : PresentationFamily X) :
    ∀ R' ∈ restrictSpace X ρ, ∃ i : {i : m.ι // m.A i ≤ ξ}, R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  intro R' hR'
  obtain ⟨R, hBel, -⟩ := id hR'
  obtain ⟨i, hi⟩ := m.cover R hBel.1
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hi).trans hBel.2.1
  exact ⟨⟨i, hle⟩, ((h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle).2.2.1 R').2 ⟨hR', R, hi, hBel⟩⟩

lemma exists_isReparametrization_restrictPres (hB : SubalgebraSpecProperties k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X)
    (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X) (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') :
    ∀ i l : {i : m.ι // m.A i ≤ ξ}, ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) ∩
      spec (GlobalPresentations.normalization (residueImage ρ (m.A l.1))), (restrictPres m hex i).T = (restrictPres m hex l).T ∧
      ∃ c, IsReparametrization R' c ∧ ∀ f, (restrictPres m hex l).τ f = subst c ((restrictPres m hex i).τ f) := by
  obtain ⟨-, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  rintro i l R' ⟨h1, h2⟩
  have hc1 := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  have hc2 := h4 (m.A l.1) (m.chart l.1).1 (m.chart l.1).2.1 l.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc1.2.2.1 R').1 h1
  obtain ⟨-, R2, hR2, hB2⟩ := (hc2.2.2.1 R').1 h2
  have hloc : IsLocalSubalgebra R' := (hB.pt ⟨_, hc1.2.1, h1⟩).1
  obtain rfl := huniq R' R1 R2 hloc hB1 hB2
  obtain ⟨hT, c, hc, hf⟩ := m.compat i.1 l.1 R1 ⟨hR1, hR2⟩
  refine ⟨?_, (hI.rep ξ ρ (m.p i.1) (restrictPres m hex i) (m.p l.1) (restrictPres m hex l) R1 R' hρ.1 hB1.2.1 hB1.2.2.1
    (inducesPresentation_restrictPres m hex i) (inducesPresentation_restrictPres m hex l)).1 ⟨c, hc, hf⟩⟩
  obtain ⟨-, -, ⟨hT1, e1⟩, -⟩ := inducesPresentation_restrictPres m hex i
  obtain ⟨-, -, ⟨hT2, e2⟩, -⟩ := inducesPresentation_restrictPres m hex l
  rw [e1, e2]
  congr 1
  exact Subtype.ext hT

noncomputable def restrictFamily (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ) :
    PresentationFamily V' where
  ι := {i : m.ι // m.A i ≤ ξ}
  fin := by have := m.fin; infer_instance
  A i := GlobalPresentations.normalization (residueImage ρ (m.A i.1))
  p := restrictPres m hex
  chart i := by rw [hV']; exact isAffineChart_normalization_residueImage hB hK hAlg hI hRB hX hξ hρ m hex i
  cover := by rw [hV']; exact exists_mem_spec_normalization_residueImage hB hRB hX hξ hρ m
  compat := exists_isReparametrization_restrictPres hB hI hRB hX hξ hρ m hex

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
