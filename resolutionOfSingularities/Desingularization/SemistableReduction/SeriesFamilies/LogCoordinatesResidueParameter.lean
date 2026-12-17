import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.SeparableResidueAdjoin
open MvPolynomial IsLocalRing
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsLogCoordinatesWithResidueParameter : ExistsLogCoordinatesWithResidueParameter k := by
  intro K K' _ _ _ _ i R₀ S ν d W hR₀ hS hmap hν hH1 hH2 hW hsep πS c
  have := ExistsLogCoordinatesWithResidueParameter.isLocalRing_of_isLocalSubalgebra S hS
  have hmemW : ∀ j, (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j ∈ S := fun j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa using hν.1
    · simpa using hmap ⟨W l, (by simpa using (hW.1 (X l) (X_ne_zero l)).1), rfl⟩
  set w : Fin (d + 1) → S := fun j => ⟨_, hmemW j⟩ with hwdef
  have hw : ∀ j, (w j : K') = (Fin.cons ν (fun l => i (W l)) : Fin (d + 1) → K') j :=
    fun j => rfl
  have hsepx := ExistsLogCoordinatesWithResidueParameter.isSeparable_residueField_adjoin_residue i R₀ S ν W hmap hν hH1 hH2 hsep w hw
  have hsep' : ∀ f ∈ S, ∃ q : MvPolynomial (Option (Fin (d + 1))) k,
      aeval (fun o => Option.elim o f (fun j => (w j : K'))) q ∈ Desingularization.LogRegularModels.nonUnits S ∧
      Desingularization.LogRegularModels.IsUnitIn S (aeval (fun o => Option.elim o f (fun j => (w j : K'))) (pderiv none q)) := by
    intro f hf
    obtain ⟨q, hq0, hq1⟩ :=
      ExistsHomogeneousLogCoord.exists_mvPolynomial_eval_eq_zero_pderiv_ne_zero (fun j => residue S (w j)) (residue S ⟨f, hf⟩) (hsepx _)
    have e1 := ExistsHomogeneousLogCoord.optionElim_coe S ⟨f, hf⟩ w
    simp only at e1
    refine ⟨q, ?_, ?_⟩
    · rw [e1, ExistsHomogeneousLogCoord.aeval_coe, ExistsHomogeneousLogCoord.mem_nonUnits_coe_iff_residue_eq_zero, ExistsHomogeneousLogCoord.residue_aeval,
        ExistsHomogeneousLogCoord.residue_optionElim]
      exact hq0
    · rw [e1, ExistsHomogeneousLogCoord.aeval_coe, ExistsHomogeneousLogCoord.isUnitIn_coe_iff_residue_ne_zero, ExistsHomogeneousLogCoord.residue_aeval,
        ExistsHomogeneousLogCoord.residue_optionElim]
      exact hq1
  have hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis S (fun j => (w j : K')) := by
    refine ⟨fun p hp => ExistsLogCoordinatesWithResidueParameter.isUnitIn_aeval_cons_of_ne_zero i R₀ S ν W hH1 hW p hp, fun f hf => ?_⟩
    obtain ⟨q, hq0, hq1⟩ := hsep' f hf
    refine ⟨q, ?_, hq0⟩
    rintro rfl
    simp only [map_zero] at hq1
    exact hq1.2.1 rfl
  have hd : c.d = d + 1 := by
    have h1 := ExistsHomogeneousLogCoord.trdeg_residueField_eq_of_isResidueBasis S c.W c.res
    have h2 := ExistsHomogeneousLogCoord.trdeg_residueField_eq_of_isResidueBasis S _ hres
    exact_mod_cast h1.symm.trans h2
  have hdim : Algebra.trdeg k K' = ((c.r + c.c + (d + 1) : ℕ) : Cardinal) := by
    rw [← hd]
    exact c.dim
  let c' : Desingularization.LogRegularModels.LogCoordinates S πS :=
    LogCoordinates.mk c.r c.c (d + 1) c.e c.Q c.y (fun j => (w j : K')) c.fg c.sat c.gen
      c.maxl hres hsep' hdim c.bdry
  exact ⟨hd, c', rfl, rfl, rfl, fun a => rfl, fun a => rfl, fun a => rfl⟩

end Desingularization.SemistableReduction.BallFamilies
