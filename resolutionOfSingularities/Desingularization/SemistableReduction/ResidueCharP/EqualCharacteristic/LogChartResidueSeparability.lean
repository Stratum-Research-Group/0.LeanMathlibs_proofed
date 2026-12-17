import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueSeparable
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints IsLocalRing Polynomial
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

namespace LogChartBase
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

end LogChartBase
open Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartBase Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability in
theorem logChartResidueSeparable_of_specLocalization (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.LogChartResidueSeparable vk := by
  intro K _ _ π A r c d e Q y W a₀ hLog p hp s g hg hF d' W' hW'L _ hsepL f hf
  classical
  have hR : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  set R := localizationAt A p with hRdef
  have hA : IsAffineChart A := hLog.1
  obtain ⟨hPA, hEt⟩ := hLog.2.2.1
  have hAR : A ≤ R := le_of_mem_spec hB hR
  have : IsLocalRing R := hB.loc_iff.1 (hB.spec_iff.1 hR).1
  set L := Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) with hLdef
  have hLR : L ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hg l).1
    · exact hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  let WR : Fin d' → R := fun j => ⟨W' j, hLR (hW'L j)⟩
  let w : Fin d' → ResidueField R := fun j => residue R (WR j)
  let S : Set (ResidueField R) := {z | ∃ x, ∃ hx : x ∈ R, x ∈ L ∧ z = residue R ⟨x, hx⟩}
  let F0 : Subfield (ResidueField R) := Subfield.closure ((algebraMap vk.integer (ResidueField R)).range : Set (ResidueField R))
  let φ : vk.integer →+* F0 := (algebraMap vk.integer (ResidueField R)).codRestrict F0
    (fun a => Subfield.subset_closure ⟨a, rfl⟩)
  let _ : Algebra vk.integer F0 := φ.toAlgebra
  have : IsScalarTower vk.integer F0 (ResidueField R) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e1 : ∀ (v : Option (Fin d') → ResidueField R) (T : MvPolynomial (Option (Fin d')) vk.integer),
      MvPolynomial.aeval v (MvPolynomial.map (algebraMap vk.integer F0) T) = MvPolynomial.aeval v T :=
    fun v T => by rw [MvPolynomial.aeval_map_algebraMap]
  have h1 : ∀ z ∈ S, ∃ P : MvPolynomial (Option (Fin d')) F0,
      MvPolynomial.aeval (fun o => Option.elim o z w) P = 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o z w) (MvPolynomial.pderiv none P) ≠ 0 := by
    rintro z ⟨x, hx, hxL, rfl⟩
    obtain ⟨P, hPo, hP, hP'⟩ := hsepL x hxL
    obtain ⟨P', rfl⟩ := exists_map_eq_of_valuation_coeff_le_one P hPo
    rw [MvPolynomial.aeval_map_algebraMap] at hP
    rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] at hP'
    refine ⟨MvPolynomial.map (algebraMap vk.integer F0) P', ?_, ?_⟩
    · rw [e1, ← residue_aeval_option_elim, ← mem_nonunitsIn_iff_residue_eq_zero hB, coe_aeval_option_elim]; exact hP
    · rw [MvPolynomial.pderiv_map, e1, ← residue_aeval_option_elim, ← isUnitIn_iff_residue_ne_zero hB]
      have hmem := (MvPolynomial.aeval (fun o => Option.elim o (⟨x, hx⟩ : R) WR)
        (MvPolynomial.pderiv none P')).2
      rw [coe_aeval_option_elim] at hmem ⊢
      by_contra hU
      exact hP' ⟨hmem, hU⟩
  have h2 : ∀ T : Subfield (ResidueField R), S ⊆ T → ∀ z : ResidueField R, ∃ ν : (ResidueField R)[X],
      (∀ i, ν.coeff i ∈ T) ∧ ν.eval z = 0 ∧ ν.derivative.eval z ≠ 0 := fun T hST z =>
    exists_separable_polynomial_residueField_of_isEtaleInclusion hB hPA hAR hEt hA hR T (fun a => residue_monoidTermAlgebra_mem hB e Q y W g (hPA.trans hAR) hg hF T
      (fun x hx hxL => hST ⟨x, hx, hxL, rfl⟩) a) z
  obtain ⟨P, h0, h0'⟩ := exists_separable_mvPolynomial_of_tower (k := F0) w S h1 h2 (residue R ⟨f, hf⟩)
  obtain ⟨D, ⟨D0, rfl⟩, hD0, hDs⟩ := exists_common_denominator_of_finset (algebraMap vk.integer (ResidueField R)).range
    (P.support.image fun n => ((P.coeff n : F0) : ResidueField R)) (by
      intro x hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      exact (P.coeff n).2)
  have hall : ∀ n, ∃ a : vk.integer, algebraMap vk.integer (ResidueField R) a =
      algebraMap vk.integer (ResidueField R) D0 * ((P.coeff n : F0) : ResidueField R) := by
    intro n
    by_cases hn : n ∈ P.support
    · exact hDs _ (Finset.mem_image.2 ⟨n, hn, rfl⟩)
    · exact ⟨0, by rw [MvPolynomial.notMem_support_iff.1 hn]; simp⟩
  choose cf hcf using hall
  set P' : MvPolynomial (Option (Fin d')) vk.integer := ∑ n ∈ P.support, MvPolynomial.monomial n (cf n) with hP'def
  have hmap : MvPolynomial.map (algebraMap vk.integer F0) P' = MvPolynomial.C (φ D0) * P := by
    rw [hP'def, map_sum]
    simp only [MvPolynomial.map_monomial]
    conv_rhs => rw [← P.support_sum_monomial_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.C_mul_monomial]
    congr 1
    exact Subtype.ext (hcf n)
  have hφ0 : algebraMap F0 (ResidueField R) (φ D0) ≠ 0 := hD0
  refine ⟨MvPolynomial.map (algebraMap vk.integer k) P', fun n => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (P'.coeff n).2
  · rw [MvPolynomial.aeval_map_algebraMap]
    have := (mem_nonunitsIn_iff_residue_eq_zero hB (MvPolynomial.aeval (fun o => Option.elim o (⟨f, hf⟩ : R) WR) P')).2
      (by rw [residue_aeval_option_elim, ← e1, hmap, map_mul, h0, mul_zero])
    rwa [coe_aeval_option_elim] at this
  · rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap]
    have := (isUnitIn_iff_residue_ne_zero hB (MvPolynomial.aeval (fun o => Option.elim o (⟨f, hf⟩ : R) WR)
      (MvPolynomial.pderiv none P'))).2 (by
        rw [residue_aeval_option_elim, ← e1, ← MvPolynomial.pderiv_map, hmap, MvPolynomial.pderiv_C_mul, map_mul,
          MvPolynomial.aeval_C]
        exact mul_ne_zero hφ0 h0')
    rwa [coe_aeval_option_elim] at this

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
