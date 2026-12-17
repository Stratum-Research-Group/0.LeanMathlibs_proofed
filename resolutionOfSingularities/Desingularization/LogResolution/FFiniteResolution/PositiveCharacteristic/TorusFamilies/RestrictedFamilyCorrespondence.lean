import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictedPresentation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : BirationalSpace k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma exists_eq_restrictPres_of_mem_restrictFamily (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverInClosure X ρ R' R) {p' : LocalPresentation k K'}
    (hp' : p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R') :
    ∃ i : {i : m.ι // m.A i ≤ ξ}, p' = restrictPres m hex i ∧ R ∈ spec (m.A i.1) ∧
      R' ∈ spec (GlobalPresentations.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨hvar, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨i, rfl, R₀', hR₀', hd⟩ := hp'
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc.2.2.1 R₀').1 hR₀'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hvar hR'
  have hB1' : LiesOverInClosure X ρ R' R1 := ⟨hB1.1, hB1.2.1, dominates_trans hd hB1.2.2⟩
  obtain rfl := huniq R' R1 R hloc hB1' hBel
  exact ⟨i, rfl, hR1, (hc.2.2.1 R').2 ⟨hR', R1, hR1, hBel⟩⟩

lemma exists_mem_restrictFamily_inducesPresentation (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverInClosure X ρ R' R) {p : LocalPresentation k K}
    (hp : p ∈ m.presentationsAt R) :
    ∃ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', InducesPresentation ξ ρ p p' := by
  obtain ⟨i, rfl, hRi⟩ := exists_eq_presentation_of_mem_presentationsAt hB hV hX m hBel.1 hp
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hRi).trans hBel.2.1
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  have hc := h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle
  exact ⟨restrictPres m hex ⟨i, hle⟩, ⟨⟨i, hle⟩, rfl, R', (hc.2.2.1 R').2 ⟨hR', R, hRi, hBel⟩, dominates_refl R'⟩,
    inducesPresentation_restrictPres m hex ⟨i, hle⟩⟩

lemma restrictFamily_presentationsAt_correspond (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hAlg : CarrierBaseChange k) (hI : InducedPresentationProperties k) (hRB : ClosureNormalizationProperties k) (hV : VarietyProperties k)
    (hX : IsNormalSeparatedVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', InducesPresentation ξ ρ (m.p i.1) p') (V' : BirationalSpace k K') (hV' : V' = restrictSpace X ρ) :
    ∀ R' ∈ V', ∀ R, LiesOverInClosure X ρ R' R →
      (∀ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', ∃ p ∈ m.presentationsAt R, InducesPresentation ξ ρ p p') ∧
      ∀ p ∈ m.presentationsAt R, ∃ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', InducesPresentation ξ ρ p p' := by
  intro R' hR' R hBel
  have hR'' : R' ∈ restrictSpace X ρ := hV' ▸ hR'
  refine ⟨fun p' hp' => ?_, fun p hp => exists_mem_restrictFamily_inducesPresentation hB hK hAlg hI hRB hV hX hξ hρ m hex V' hV' hR'' hBel hp⟩
  obtain ⟨i, rfl, hRi, -⟩ := exists_eq_restrictPres_of_mem_restrictFamily hB hK hAlg hI hRB hV hX hξ hρ m hex V' hV' hR'' hBel hp'
  exact ⟨m.p i.1, presentation_mem_presentationsAt_of_mem_spec m i.1 hRi, inducesPresentation_restrictPres m hex i⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
