import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RestrictedIdealLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem restrictIdeal_eq_span_of_eq_span_const {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (X : ModelSpace vk K) {ξ : Subalgebra vk.integer K}
    {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (π : IdealSheaf vk K) (ϖ : k) (hc : ∀ R ∈ X, π R = span R {algebraMap k K ϖ})
    (R' : Subalgebra vk.integer K') (hR' : R' ∈ restrictedSpace X ρ) : restrictIdeal X ρ π R' = span R' {algebraMap k K' ϖ} := by
  apply Set.Subset.antisymm
  · apply SetLike.coe_subset_coe.2
    apply Submodule.span_le.2
    rintro z ⟨R, hBel, f, hf, rfl⟩
    rw [hc R hBel.1] at hf
    have hf' : (f : K) ∈ Submodule.span R {algebraMap k K ϖ} := hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf'
    have haξ : (a : K) ∈ ξ := hBel.2.1 a.2
    have e : f = ⟨(a : K), haξ⟩ * ⟨algebraMap k K ϖ, algebraMap_mem_of_isResidueMap hρ ϖ⟩ := by
      apply Subtype.ext
      show (f : K) = (a : K) * algebraMap k K ϖ
      rw [← ha, Subalgebra.smul_def, smul_eq_mul]
    have hm : ρ ⟨(a : K), haξ⟩ ∈ R' := hBel.2.2.1 (Subalgebra.mem_map.2 ⟨⟨a, haξ⟩, a.2, rfl⟩)
    rw [e, map_mul, apply_algebraMap_of_isResidueMap hρ]
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hm⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · apply SetLike.coe_subset_coe.2
    apply Submodule.span_le.2
    rintro z rfl
    obtain ⟨R, hBel, -⟩ := hR'
    refine Submodule.subset_span ⟨R, hBel, ⟨algebraMap k K ϖ, algebraMap_mem_of_isResidueMap hρ ϖ⟩, ?_, apply_algebraMap_of_isResidueMap hρ ϖ⟩
    rw [hc R hBel.1]; exact Submodule.subset_span rfl

theorem existsResidueFrame_of_torusPresentationProperties (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hG : CommutativeAlgebra.GradedSubalgebraProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk)
    (hNI : CommutativeAlgebra.NormalizationGradingInvariant vk) (hT : TorusPresentationProperties vk) (hRB : SemistableBlowups.NormalizedClosureRestrictionProperties vk) (hCB : SemistableBlowups.CutConsequencesOfHorizontal vk) : ExistsResidueFrame vk := by
  intro A ξ K' _ _ ρ φ r c hξX hρ hSSt hφ h1 hφπ hcut
  subst hφπ
  obtain ⟨O, -, hOi, hξO, -⟩ := A.F.inv ξ hξX
  have hkeep : MapsCoeffsInto A.c.tor.τ (nonunitsIn ξ) := by
    have := hSSt ξ hξX A.c.tor (Or.inl rfl)
    have e : closureIdeal ξ ξ = nonunitsIn ξ := by
      ext f; exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
    rwa [e] at this
  have hind := iSupIndep_imageGradingPiece_of_sum_eq_zero hρ (residue_eq_zero_of_sum_eq_zero hB hG hT hρ hOi hξO A.c.isTor hkeep)
  have hfr := exists_eq_div_mem_iSup_imagePiece_of_isResidueMap hB hG hρ hOi hξO
  refine ⟨{ X := restrictedSpace A.variety ρ, G := imageGrading A.F.G ξ ρ hρ hind hfr, π := restrictIdeal A.variety ρ A.F.π,
            var := (hRB A.variety ξ ρ A.F.var hξX hρ).1, inv := ?_, idl := ?_, πinv := ?_, reg := ?_,
            ϖ := A.F.ϖ, nrm := A.F.nrm, const := restrictIdeal_eq_span_of_eq_span_const vk A.variety hρ _ A.F.ϖ A.F.const },
    ?_, rfl, fun _ _ => rfl, fun l x => mem_imageGradingPiece_iff hρ⟩
  · intro R' hR'
    obtain ⟨A', S', hc, hi, hs, hsub, -⟩ :=
      exists_affineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', hc, hi, hs, hsub⟩
  · apply hI.loc
    intro R' hR'
    obtain ⟨A', S', hc, -, hs, -, hg, -, hne, hfin⟩ :=
      exists_affineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hs, hfin, hg, hne⟩
  · apply hI.inv_loc
    intro R' hR'
    obtain ⟨A', S', hc, hi, hs, -, hg, hh, -⟩ :=
      exists_affineChart_isGeneratedOn_restrictIdeal hB hG hI hNI hRB A hξX hρ hφ.1 h1 (hind := hind) (hfr := hfr) R' hR'
    exact ⟨A', S', hc, hi, hs, hg, hh⟩
  · intro R' hR' h1'
    exact hasLogCoordinates_restrictIdeal hB hI hV hRB hCB A hξX hρ hφ.1 (fun _ _ h => h) hcut R' hR' h1'
  · intro R' hR'
    exact isPrincipalAt_restrictIdeal hB hI hV hRB A hξX hρ hφ.1 hφ.2 R' hR'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
