import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.ResidueOfMonomialSubalgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SeparableMvPolynomialOverSubfields
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartResidueField
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts IsLocalRing Polynomial
universe u

namespace SeparablePresentations
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_aeval_option_elim {R : Subalgebra k K} {d : ℕ} (x : R) (WR : Fin d → R)
    (P : MvPolynomial (Option (Fin d)) k) :
    ((MvPolynomial.aeval (fun o => Option.elim o x WR) P : R) : K) =
      MvPolynomial.aeval (fun o => Option.elim o (x : K) fun j => (WR j : K)) P := by
  rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem residue_aeval_option_elim {R : Subalgebra k K} [IsLocalRing R] {d : ℕ} (x : R) (WR : Fin d → R)
    (P : MvPolynomial (Option (Fin d)) k) :
    residue R (MvPolynomial.aeval (fun o => Option.elim o x WR) P) =
      MvPolynomial.aeval (fun o => Option.elim o (residue R x) fun j => residue R (WR j)) P := by
  show Ideal.Quotient.mkₐ k (maximalIdeal R) _ = _
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem mem_nonUnits_iff_residue_eq_zero (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} [IsLocalRing R] (t : R) :
    (t : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ residue R t = 0 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
  exact ⟨fun h => h.2, fun h => ⟨t.2, h⟩⟩

theorem isUnitIn_iff_residue_ne_zero (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} [IsLocalRing R] (t : R) :
    Desingularization.LogRegularModels.IsUnitIn R (t : K) ↔ residue R t ≠ 0 := by
  rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not, hB.isU_iff]

end SeparablePresentations

open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SeparablePresentations in
theorem logChartResidueFieldSeparable_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.LogChartResidueFieldSeparable k := by
  intro K _ _ π A r c d e Q y W a₀ hLog p hp s g hg hF d' W' hW'L _ hsepL f hf
  classical
  have hR : Desingularization.LogRegularModels.localizationAt A p ∈ Desingularization.LogRegularModels.spec A := ⟨p, hp, rfl⟩
  set R := Desingularization.LogRegularModels.localizationAt A p with hRdef
  have hA : Desingularization.LogRegularModels.IsAffineChart A := hLog.1
  obtain ⟨hPA, hEt⟩ := hLog.2.2.2.2.1
  have hAR : A ≤ R := le_of_mem_spec hB hR
  have : IsLocalRing R := hB.loc_iff.1 (hB.spec_iff.1 hR).1
  set L := Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪ Set.range W) with hLdef
  have hLR : L ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hg l).1
    · exact hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  let WR : Fin d' → R := fun j => ⟨W' j, hLR (hW'L j)⟩
  let w : Fin d' → ResidueField R := fun j => residue R (WR j)
  let S : Set (ResidueField R) := {z | ∃ x, ∃ hx : x ∈ R, x ∈ L ∧ z = residue R ⟨x, hx⟩}
  have h1 : ∀ z ∈ S, ∃ P : MvPolynomial (Option (Fin d')) k,
      MvPolynomial.aeval (fun o => Option.elim o z w) P = 0 ∧
      MvPolynomial.aeval (fun o => Option.elim o z w) (MvPolynomial.pderiv none P) ≠ 0 := by
    rintro z ⟨x, hx, hxL, rfl⟩
    obtain ⟨P, hP, hP'⟩ := hsepL x hxL
    refine ⟨P, ?_, ?_⟩
    · rw [← residue_aeval_option_elim, ← mem_nonUnits_iff_residue_eq_zero hB, coe_aeval_option_elim]; exact hP
    · rw [← residue_aeval_option_elim, ← isUnitIn_iff_residue_ne_zero hB]
      have hmem := (MvPolynomial.aeval (fun o => Option.elim o (⟨x, hx⟩ : R) WR)
        (MvPolynomial.pderiv none P)).2
      rw [coe_aeval_option_elim] at hmem ⊢
      by_contra hU
      exact hP' ⟨hmem, hU⟩
  have h2 : ∀ T : Subfield (ResidueField R), S ⊆ T → ∀ z : ResidueField R, ∃ ν : (ResidueField R)[X],
      (∀ i, ν.coeff i ∈ T) ∧ ν.eval z = 0 ∧ ν.derivative.eval z ≠ 0 := fun T hST z =>
    exists_separable_poly_coeff_mem_of_isEtaleInclusion hB hPA hAR hEt hA hR T (fun a => residue_monomialSubalgebra_mem hB e Q y W g (hPA.trans hAR) hg hF T
      (fun x hx hxL => hST ⟨x, hx, hxL, rfl⟩) a) z
  obtain ⟨P, h0, h0'⟩ := exists_separable_mvPolynomial_of_forall_subfield w S h1 h2 (residue R ⟨f, hf⟩)
  refine ⟨P, ?_, ?_⟩
  · have := (mem_nonUnits_iff_residue_eq_zero hB (MvPolynomial.aeval (fun o => Option.elim o (⟨f, hf⟩ : R) WR) P)).2
      (by rw [residue_aeval_option_elim]; exact h0)
    rwa [coe_aeval_option_elim] at this
  · have := (isUnitIn_iff_residue_ne_zero hB (MvPolynomial.aeval (fun o => Option.elim o (⟨f, hf⟩ : R) WR)
      (MvPolynomial.pderiv none P))).2 (by rw [residue_aeval_option_elim]; exact h0')
    rwa [coe_aeval_option_elim] at this

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
