import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonunitsGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MaximalIdealCotangentGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousMonomialBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [IsAlgClosed k]

theorem existsHomogeneousLogCoord_of_properties (hB : SpecLocalizationProperties vk) (hGr : GradedSubalgebraProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk) :
    ExistsHomogeneousLogCoord vk := by
  intro K _ _ j Gr π A R S hA hGA hR hmax hSA hShom hS0 hπ c
  obtain ⟨hlocR, hloc⟩ := hB.spec_iff.1 hR
  have hAR : A ≤ R := hloc.1
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  obtain ⟨e', he'hom, he'u⟩ := exists_isHomogeneous_monomialBase_isUnitIn_div hB hT hK hTermMemMonomialsAndNonUnitIff Gr π A R S hA hGA hR hSA hShom hS0 hπ c
  set Mk : Set K := {f | ∃ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t ∧ f = monomialTerm c.e q}
  set Mk' : Set K := {f | ∃ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t ∧ f = monomialTerm e' q}
  have hte : ∀ (e₁ e₂ : Fin c.r → Kˣ) (q : k × (Fin c.r → ℤ)),
      monomialTerm e₁ q = LogCharts.laurentMonomial e₁ q.2 / LogCharts.laurentMonomial e₂ q.2 * monomialTerm e₂ q := by
    intro e₁ e₂ q
    have h2 := laurentMonomial_ne_zero e₂ q.2
    show algebraMap k K q.1 * LogCharts.laurentMonomial e₁ q.2 = LogCharts.laurentMonomial e₁ q.2 / LogCharts.laurentMonomial e₂ q.2 * (algebraMap k K q.1 * LogCharts.laurentMonomial e₂ q.2)
    field_simp
  have htr : ∀ Y : Set K, span R (Mk ∪ Y) = span R (Mk' ∪ Y) := by
    intro Y
    apply span_eq_of_subset_span_of_subset_span
    · rintro f (⟨q, hq, hq0, hqn, rfl⟩ | hf)
      · have hmem : monomialTerm e' q ∈ span R (Mk' ∪ Y) := subset_span R _ (Or.inl ⟨q, hq, hq0, hqn, rfl⟩)
        rw [hte c.e e' q]; exact mul_mem_span (he'u q.2).1 hmem
      · exact subset_span R _ (Or.inr hf)
    · rintro f (⟨q, hq, hq0, hqn, rfl⟩ | hf)
      · have hmem : monomialTerm c.e q ∈ span R (Mk ∪ Y) := subset_span R _ (Or.inl ⟨q, hq, hq0, hqn, rfl⟩)
        have hu := (isUnitIn_inv (he'u q.2)).1
        rw [inv_div] at hu
        rw [hte e' c.e q]; exact mul_mem_span hu hmem
      · exact subset_span R _ (Or.inr hf)
  have hmaxl' : nonunitsIn R = span R (Mk' ∪ Set.range c.y) := c.maxl.trans (htr _)
  set Hk : Set K := {f | f ∈ A ∧ f ∈ nonunitsIn R ∧ IsHomogeneous Gr f}
  have hM' : Mk' ⊆ nonunitsIn R := fun f hf => by rw [hmaxl']; exact subset_span R _ (Or.inl hf)
  have hy : ∀ i, c.y i ∈ nonunitsIn R := fun i => by rw [hmaxl']; exact subset_span R _ (Or.inr ⟨i, rfl⟩)
  obtain ⟨y', hy'H, hy'span⟩ := exists_mem_or_eq_zero_nonunitsIn_eq_span R Mk' Hk c.y hM' (fun f hf => hf.2.1) hy hmaxl' hmax
  obtain ⟨T, hTfin, hThom, hAT⟩ := hGr.gens hGA hA.1
  set Tf := hTfin.toFinset
  have hTf : (Tf : Set K) = T := hTfin.coe_toFinset
  have hTA : Algebra.adjoin vk.integer (Tf : Set K) ≤ R := by rw [hTf, ← hAT]; exact hAR
  have hloc' : ∀ x ∈ R, ∃ a ∈ Algebra.adjoin vk.integer (Tf : Set K), ∃ b ∈ Algebra.adjoin vk.integer (Tf : Set K),
      IsUnitIn R b ∧ x = a / b := by
    rw [hTf, ← hAT]; exact hloc.2
  obtain ⟨d', W', hW'T, hres', hsep'⟩ := exists_isResidueTranscendenceBasis_subset_generators R Tf hTA hloc'
  have hd : d' = c.d := LogCharts.RegularityOfSemistableCharts.card_eq_of_isResidueTranscendenceBasis R W' c.W hres' c.res
  let c' : LogCoordinates R (π R) :=
    { r := c.r, c := c.c, d := d', m := c.m, e := e', t := c.t, y := y', W := W', hor := c.hor, sharp := c.sharp,
      maxl := hy'span, res := hres', sep := hsep', dim := by rw [c.dim, hd], bdry := c.bdry }
  refine ⟨c', he'hom, fun i => ?_, fun i => ?_, rfl, fun q => Iff.rfl⟩
  · rcases hy'H i with h | h
    · exact h.2.2
    · show IsHomogeneous Gr (y' i); rw [h]; exact ⟨0, (Gr.pc 0).zero_mem⟩
  · show IsHomogeneous Gr (W' i)
    exact hThom _ (by rw [← hTf]; exact hW'T i)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
