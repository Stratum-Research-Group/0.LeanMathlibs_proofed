import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.ModelOfSeparatedScheme
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.IdealSheafOfGenerators
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.Normalization.NormalizationFiniteType
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels.AffineSectionsImage
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.BlowupModels.SectionsImage
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem mem_sectionsImage_of_forall_mem_stalkSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) {r : K}
    (h : ∀ x ∈ U, r ∈ M.stalkSubalgebra x) : r ∈ sectionsImage M U hη := by
  have h1 : r ∈ Submodule.span (sectionsImage M U hη) ({1} : Set K) := mem_span_sectionsImage_of_forall M hU hη fun x hx => by
    have := (Submodule.span (M.stalkSubalgebra x) ({1} : Set K)).smul_mem (⟨r, h x hx⟩ : M.stalkSubalgebra x) (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at ha
  exact ha ▸ a.2

theorem isAffineChart_sectionsImage {O' : Type u} [CommRing O'] (κ : O' ≃+* vk.integer) (pz : S ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k))
    (hnc : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) :
    IsAffineChart (sectionsImage M U hη) := by
  obtain ⟨A', hA', hfg, hfrac⟩ := Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.exists_fg_isFractionSubalgebra_sections M.toValuedFunctionFieldModel κ pz hfn hη hU
  have e : A' = sectionsImage M U hη := by
    ext y
    rw [hA' y]
    exact Iff.rfl
  subst e
  refine ⟨hfg, hfrac, fun x hx => mem_sectionsImage_of_forall_mem_stalkSubalgebra M hU hη fun y hy => ?_⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.Basics.Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Desingularization.SemistableReduction.NormalizedBlowups.NormalizationModel.isFractionSubalgebra_stalkSubalgebra M.toValuedFunctionFieldModel y) (hnc y) x
    (isIntegral_mono (sectionsImage_le_stalkSubalgebra M hy) hx)

end Desingularization.SemistableReduction.BlowupModels.AffineSectionsImage

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.BlowupModels Desingularization.SemistableReduction.BlowupModels.SectionsImage Desingularization.SemistableReduction.BlowupModels.AffineSectionsImage
universe u

theorem existsIdealSheafOfCoherentIdeal : ExistsIdealSheafOfCoherentIdeal.{u} := by
  intro k _ vk _ O' _ _ _ κ Zn _ pn _ _ _ Ks _ _ Mn 𝒳 𝔰 _ hfn hnc _ hI hpts
  let M : SeparatedModel Zn vk Ks := ofSeparatedOver Mn κ pn hfn
  have hJ : IsLocallyFinitelyGenerated M 𝔰 := by
    intro U hU hη
    have hsp : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (sectionsImage M U hη) ⊆ 𝒳 := by
      intro R hR
      obtain ⟨x, -, rfl⟩ := exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
      exact hpts x
    obtain ⟨T, hT, hTA, hT0, hTJ⟩ := hI _ (isAffineChart_sectionsImage M κ pn hfn hnc hU hη) hsp
    exact ⟨T, hT, hTA, hT0, fun x hx => hTJ _ (stalkSubalgebra_mem_spec M hU hx)⟩
  exact ⟨idealSheaf M hJ, fun x => idealOfIdealSheaf_idealSheaf M hJ x⟩

end Desingularization.SemistableReduction.LevelIdeals
