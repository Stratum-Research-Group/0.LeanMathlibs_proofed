import Desingularization.SemistableReduction.SeriesFamilies.InducedPresentationRestriction
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : Desingularization.LogRegularModels.Model k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma exists_eq_inducedPresentation_of_mem_presentationsAt (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverPoint X ρ R' R) {p' : LocalPresentation k K'}
    (hp' : p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R') :
    ∃ i : {i : m.ι // m.A i ≤ ξ}, p' = inducedPresentation m hex i ∧ R ∈ Desingularization.LogRegularModels.spec (m.A i.1) ∧
      R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨hvar, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨i, rfl, R₀', hR₀', hd⟩ := hp'
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc.2.2.1 R₀').1 hR₀'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_variety hB hV hvar hR'
  have hB1' : LiesOverPoint X ρ R' R1 := ⟨hB1.1, hB1.2.1, dominates_trans hd hB1.2.2⟩
  obtain rfl := huniq R' R1 R hloc hB1' hBel
  exact ⟨i, rfl, hR1, (hc.2.2.1 R').2 ⟨hR', R1, hR1, hBel⟩⟩

lemma exists_induced_mem_restrictFamily_presentationsAt (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverPoint X ρ R' R) {p : LocalPresentation k K}
    (hp : p ∈ m.presentationsAt R) :
    ∃ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', Induces ξ ρ p p' := by
  obtain ⟨i, rfl, hRi⟩ := exists_eq_presentation_mem_spec hB hV hX m hBel.1 hp
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hRi).trans hBel.2.1
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  have hc := h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle
  exact ⟨inducedPresentation m hex ⟨i, hle⟩, ⟨⟨i, hle⟩, rfl, R', (hc.2.2.1 R').2 ⟨hR', R, hRi, hBel⟩, dominates_refl R'⟩,
    induces_inducedPresentation m hex ⟨i, hle⟩⟩

lemma restrictFamily_lifts_presentations (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : PresentationFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p') (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ) :
    ∀ R' ∈ V', ∀ R, LiesOverPoint X ρ R' R →
      (∀ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', ∃ p ∈ m.presentationsAt R, Induces ξ ρ p p') ∧
      ∀ p ∈ m.presentationsAt R, ∃ p' ∈ (restrictFamily hB hK hAlg hI hRB hX hξ hρ m hex V' hV').presentationsAt R', Induces ξ ρ p p' := by
  intro R' hR' R hBel
  have hR'' : R' ∈ restrictSpace X ρ := hV' ▸ hR'
  refine ⟨fun p' hp' => ?_, fun p hp => exists_induced_mem_restrictFamily_presentationsAt hB hK hAlg hI hRB hV hX hξ hρ m hex V' hV' hR'' hBel hp⟩
  obtain ⟨i, rfl, hRi, -⟩ := exists_eq_inducedPresentation_of_mem_presentationsAt hB hK hAlg hI hRB hV hX hξ hρ m hex V' hV' hR'' hBel hp'
  exact ⟨m.p i.1, presentation_mem_presentationsAt_of_mem_spec m i.1 hRi, induces_inducedPresentation m hex i⟩

end Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies
