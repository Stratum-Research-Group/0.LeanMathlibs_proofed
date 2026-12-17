import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartBaseChange
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

theorem logChartBaseChange_of_polytopeMonoidFinitelyGenerated (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk)
    (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : LogChartBaseChange vk := by
  intro K _ _ π π' A r c d e Q Q' y W a₀ hLC hQQ' hQ' hrad
  show IsNormal (adjoinTerms A e Q') ∧ IsLogChart π' (adjoinTerms A e Q') e Q' y W a₀
  obtain ⟨hchart, hQ, ⟨hPA, hE⟩, hLI, ha₀, ha₀0, hord, -⟩ := hLC
  have hLtop := linearIndependent_monomial_of_logMonomialsLinearIndependent e Q y W hLI
  have hPP' := monoidTermAlgebra_mono (vk := vk) e y W hQQ'
  have hP'L := monoidTermAlgebra_mono (vk := vk) e (Q := Q') y W (Set.subset_univ _)
  have hPL := monoidTermAlgebra_mono (vk := vk) e (Q := Q) y W (Set.subset_univ _)
  have hAA' := le_adjoinTerms A e Q'
  have hP'A' := monoidTermAlgebra_le_adjoinTerms A e (Q := Q) (Q' := Q') y W hPA
  have hmA : ∀ b ∈ Q, monomialTerm e b ∈ A := fun b hb => hPA (monomialTerm_mem_monoidTermAlgebra e y W hb)
  have hgen : ∀ x ∈ adjoinTerms A e Q', x ∈ Algebra.adjoin vk.integer ((A : Set K) ∪ monoidTermAlgebra (vk := vk) e Q' y W) := by
    intro x hx
    refine (Algebra.adjoin_le ?_ : adjoinTerms A e Q' ≤ _) hx
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hz)
    · exact Algebra.subset_adjoin (Or.inr (monomialTerm_mem_monoidTermAlgebra e y W ha))
  have hE' : IsEtaleInclusion (monoidTermAlgebra (vk := vk) e Q' y W) (adjoinTerms A e Q') hP'A' := by
    refine isEtaleInclusion_of_le_of_eq_tmul _ _ _ A _ hPP' hP'L hPL hPA hAA' hP'A' hgen ?_ hE
    intro t
    letI : Algebra (monoidTermAlgebra (vk := vk) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
    obtain ⟨n, x, hx⟩ := exists_eq_tmul_left e y W hQ _ le_rfl hPL (X := A) t
    exact ⟨_, x, uniformizerInvPow_ne_zero e y W n, hx⟩
  have hle := adjoinTerms_le_away A e Q' hQ hmA
  have hnorm : ∀ x : K, IsIntegral (adjoinTerms A e Q') x → x ∈ adjoinTerms A e Q' := by
    refine mem_of_isIntegral_of_isEtaleInclusion hB _ _ A _ hP'L hP'A' hAA' hchart (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) (algebraMap_uniformizer_mem A)
      ((map_ne_zero _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))) hle ?_ ?_ ?_ hE'
    · rw [← map_inv₀]; exact algebraMap_mem_monoidTermAlgebra_univ e y W _
    · obtain ⟨m, t, -, rfl⟩ := hQ'
      exact monoidTermAlgebra_polytopeMonoid_isIntegrallyClosedIn e t y W hLtop hP'L
    · intro t
      letI : Algebra (monoidTermAlgebra (vk := vk) e Q' y W) (adjoinTerms A e Q') :=
        (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
      obtain ⟨n, x, hx⟩ := exists_eq_tmul_right e y W hQ _ hPP' hP'L (X := adjoinTerms A e Q') t
      exact ⟨x, _, uniformizerInvPow_ne_zero e y W n, hx⟩
  refine ⟨hnorm, ⟨adjoinTerms_fg hM1 A e hchart.1 hQ', ?_, hnorm⟩, hQ',
    ⟨hP'A', hE'⟩, logMonomialsLinearIndependent_of_linearIndependent e Q' y W hLtop, hQQ' ha₀, ha₀0, exists_pow_div_mem_of_subset hQ hQ' hQQ' hord, hrad⟩
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hchart.2.1 x
  exact ⟨a, hAA' ha, b, hAA' hb, hb0, rfl⟩
end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
