import Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.SingletonSpanDomination
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace ModelsOfBirational

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

private theorem mem_spec_adjoin_div_of_subset (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (x' : S') (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) {t : K}
    (htJ : t ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) (ht0 : t ≠ 0)
    (hJ : M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) ⊆
      Desingularization.LogRegularModels.spanIn ((modelOfBirational M f U0 hU0).stalkSubalgebra x') {t}) :
    (modelOfBirational M f U0 hU0).stalkSubalgebra x' ∈ Desingularization.LogRegularModels.spec
      (Algebra.adjoin k (↑(M.stalkSubalgebra (f.base x')) ∪
        (fun g => g / t) '' M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')))) := by
  have hQR := dominates_modelOfBirational M f U0 hU0 x'
  have hTQ := adjoin_div_le hQR.1 ht0 hJ
  have hQloc := isLocalSubalgebra_stalkSubalgebra (modelOfBirational M f U0 hU0) hPL x'
  obtain ⟨R0, ⟨hR0, hQR0⟩, -⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hQloc hTQ
  have hRT : M.stalkSubalgebra (f.base x') ≤ Algebra.adjoin k (↑(M.stalkSubalgebra (f.base x')) ∪
      (fun g => g / t) '' M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) :=
    fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hTR0 := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR0
  have hR0loc :=
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR0).1
  have : IsLocalRing R0 :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 hR0loc
  have hR0R := dominates_of_le_of_mem_spec hRT hR0 hQR0 hQR
  have htR0 : t ∈ R0 := hTR0 (hRT (idealOfIdealSheaf_subset_stalkSubalgebra M hDU hPL I _ htJ))
  have hspan := spanIn_eq_singleton_of_subset_of_mem (subset_spanIn_singleton_of_adjoin_div_le ht0 hTR0) htJ
  obtain ⟨y', -, hR0y⟩ :=
    exists_dominated_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf (f.base x') R0 hR0R t htR0 ht0 hspan
  have hQy : Desingularization.LogRegularModels.Dominates ((modelOfBirational M f U0 hU0).stalkSubalgebra x')
      ((modelOfBirational M f U0 hU0).stalkSubalgebra y') :=
    ⟨le_trans hR0y.1 hQR0.1, hR0y.2.trans hQR0.2⟩
  have hxy : x' = y' := hDU K S' (modelOfBirational M f U0 hU0) _ x' y'
    (hPL K S' (modelOfBirational M f U0 hU0) x') ⟨le_rfl, subset_rfl⟩ hQy
  subst hxy
  rw [← eq_of_mem_spec_of_le_of_dominates hR0 hTQ hR0y hQloc]
  exact hR0

theorem space_modelOfBirational_subset_blowup (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).spaceOfStalks ⊆ Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks (M.idealOfIdealSheaf I) := by
  intro R' hR'
  obtain ⟨x', rfl⟩ := hR'
  obtain ⟨t, htJ, ht0, hspan⟩ := exists_generator_modelOfBirational M f U0 hU0 hDU hPL I hf x'
  have hJ : M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) ⊆
      Desingularization.LogRegularModels.spanIn ((modelOfBirational M f U0 hU0).stalkSubalgebra x') {t} := by
    intro z hz
    rw [← hspan]
    exact Submodule.subset_span hz
  exact ⟨M.stalkSubalgebra (f.base x'), ⟨f.base x', rfl⟩, t, htJ, ht0,
    mem_spec_adjoin_div_of_subset M f U0 hU0 hDU hPL x' I hf htJ ht0 hJ,
    dominates_modelOfBirational M f U0 hU0 x'⟩

theorem blowup_subset_space_modelOfBirational (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    Desingularization.SemistableReduction.SchemeModels.blowup M.spaceOfStalks (M.idealOfIdealSheaf I) ⊆ (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).spaceOfStalks := by
  rintro R' ⟨R, ⟨x, rfl⟩, j, hj, hj0, hR'spec, hR'R⟩
  have hTR' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'spec
  have hR'loc :=
    (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'spec).1
  have : IsLocalRing R' :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 hR'loc
  have hJR' := subset_spanIn_singleton_of_adjoin_div_le hj0 hTR'
  have hjR' : j ∈ R' :=
    hTR' (Algebra.subset_adjoin (Or.inl (idealOfIdealSheaf_subset_stalkSubalgebra M hDU hPL I x hj)))
  obtain ⟨y', rfl, hR'y⟩ := exists_dominated_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf x R' hR'R j hjR' hj0
    (spanIn_eq_singleton_of_subset_of_mem hJR' hj)
  obtain ⟨t, htJ, -, hspan⟩ := exists_generator_modelOfBirational M f U0 hU0 hDU hPL I hf y'
  have hQloc := isLocalSubalgebra_stalkSubalgebra (modelOfBirational M f U0 hU0) hPL y'
  have hJQt : M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base y')) ⊆
      Desingularization.LogRegularModels.spanIn ((modelOfBirational M f U0 hU0).stalkSubalgebra y') {t} := by
    intro z hz
    rw [← hspan]
    exact Submodule.subset_span hz
  have hJQ := subset_spanIn_singleton_of_dominates hQloc hR'y htJ hj hj0 hJQt hJR'
  have hTQ := adjoin_div_le (dominates_modelOfBirational M f U0 hU0 y').1 hj0 hJQ
  exact ⟨y', (eq_of_mem_spec_of_le_of_dominates hR'spec hTQ hR'y hQloc).symm⟩

theorem stalkSubalgebra_modelOfBirational_eq_of_one_mem (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x' : S')
    (h1 : (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) : (Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.modelOfBirational M f U0 hU0).stalkSubalgebra x' = M.stalkSubalgebra (f.base x') := by
  have hJR := idealOfIdealSheaf_subset_stalkSubalgebra M hDU hPL I (f.base x')
  have hQR := dominates_modelOfBirational M f U0 hU0 x'
  have hJ1 : M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) ⊆
      Desingularization.LogRegularModels.spanIn ((modelOfBirational M f U0 hU0).stalkSubalgebra x') {1} :=
    fun z hz => NonUnits.mem_spanIn_singleton.2 ⟨z, hQR.1 (hJR hz), (mul_one z).symm⟩
  have hspec := mem_spec_adjoin_div_of_subset M f U0 hU0 hDU hPL x' I hf h1 one_ne_zero hJ1
  have hTR : Algebra.adjoin k (↑(M.stalkSubalgebra (f.base x')) ∪
      (fun g => g / 1) '' M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) ≤
      M.stalkSubalgebra (f.base x') := by
    refine Algebra.adjoin_le (Set.union_subset subset_rfl ?_)
    rintro _ ⟨z, hz, rfl⟩
    simpa using hJR hz
  exact eq_of_mem_spec_of_le_of_dominates hspec hTR hQR (isLocalSubalgebra_stalkSubalgebra M hPL _)

omit [IsIntegral S'] [IsIso (f ∣_ U0)] [IsProper f] in
theorem isIso_restrict_of_one_mem (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ M.idealOfIdealSheaf I (M.stalkSubalgebra x)) : IsIso (f ∣_ V) := by
  have hsub : V ≤ I.support.compl := by
    intro x hx
    have hx' := not_mem_support_of_one_mem M hDU hPL I x (hV x hx)
    exact hx'
  have hW : IsIso (f ∣_ I.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ f I hf
  obtain ⟨W, hWdef⟩ : ∃ W : S.Opens, W = I.support.compl := ⟨_, rfl⟩
  rw [← hWdef] at hsub hW
  have hEq : W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hsub
  have e := morphismRestrictRestrict f W (W.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f hEq
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff e).1 (inferInstance : IsIso _)
end
end ModelsOfBirational
end Desingularization.SemistableReduction.SchemeModels
