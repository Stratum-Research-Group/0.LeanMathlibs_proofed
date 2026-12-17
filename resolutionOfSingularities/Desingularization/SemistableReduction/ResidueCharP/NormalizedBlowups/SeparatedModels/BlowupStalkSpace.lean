import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.BlowupDominatedPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace DominatingModel
open Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : SeparatedModel S vk K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem birationalModel_stalkSpace_subset_blowup (hDU : DominatingPointUnique vk) (hPL : LocalRingMemSpecSelf vk) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    (birationalModel M f U0 hU0).stalkSpace ⊆ blowup M.stalkSpace (M.idealOfIdealSheaf I) := by
  rintro _ ⟨x', rfl⟩
  obtain ⟨t, htJ, ht0, hteq⟩ := exists_span_idealOfIdealSheaf_eq_span_singleton M f U0 hU0 hDU hPL I hf x'
  have hJ : M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x')) ⊆ span ((birationalModel M f U0 hU0).stalkSubalgebra x') {t} := fun z hz => by
    rw [← hteq]; exact Submodule.subset_span hz
  have hTR' := adjoin_div_le_of_subset_span_singleton (birationalModel_dominates M f U0 hU0 x').1 ht0 hJ
  have hlocR' := isLocalSubalgebra_stalkSubalgebra (birationalModel M f U0 hU0) hPL x'
  obtain ⟨R0, ⟨hR0, hdom0⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hlocR' hTR'
  have hStalkLeAdjoin : M.stalkSubalgebra (f.base x') ≤ Algebra.adjoin vk.integer ((M.stalkSubalgebra (f.base x') : Set K) ∪
      (fun g => g / t) '' M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hd0 : Dominates R0 (M.stalkSubalgebra (f.base x')) := dominates_of_mem_spec_of_dominates hStalkLeAdjoin hR0 hdom0 (birationalModel_dominates M f U0 hU0 x')
  have : IsLocalRing R0 := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR0).1
  have hJ0 : span R0 (M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base x'))) = span R0 {t} :=
    span_eq_span_singleton_of_subset (subset_span_singleton_of_adjoin_le ht0 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR0)) htJ
  have htR0 : t ∈ R0 := hd0.1 (idealOfIdealSheaf_subset M hDU hPL I _ htJ)
  obtain ⟨y', hfy, hdy⟩ := exists_dominated_point_of_span_eq_span_singleton M f U0 hU0 hDU hPL I hf _ R0 hd0 t htR0 ht0 hJ0
  have hxy : x' = y' := hDU K S' (birationalModel M f U0 hU0) ((birationalModel M f U0 hU0).stalkSubalgebra x') x' y'
    (hPL K S' (birationalModel M f U0 hU0) x') (Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.dominates_refl _) (Desingularization.SemistableReduction.TerminalPresentations.Basics.Domination.dominates_trans hdy hdom0)
  subst hxy
  have hR0eq : R0 = (birationalModel M f U0 hU0).stalkSubalgebra x' := le_antisymm hdom0.1 hdy.1
  exact ⟨M.stalkSubalgebra (f.base x'), ⟨f.base x', rfl⟩, t, htJ, ht0, hR0eq ▸ hR0, birationalModel_dominates M f U0 hU0 x'⟩

theorem blowup_subset_birationalModel_stalkSpace (hDU : DominatingPointUnique vk) (hPL : LocalRingMemSpecSelf vk) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    blowup M.stalkSpace (M.idealOfIdealSheaf I) ⊆ (birationalModel M f U0 hU0).stalkSpace := by
  rintro R' ⟨_, ⟨x, rfl⟩, t, htJ, ht0, hspec, hdR⟩
  have : IsLocalRing R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hspec).1
  have hJR' := subset_span_singleton_of_adjoin_le ht0 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hspec)
  have hsp := span_eq_span_singleton_of_subset hJR' htJ
  obtain ⟨y', hfy, hdy⟩ := exists_dominated_point_of_span_eq_span_singleton M f U0 hU0 hDU hPL I hf x R' hdR t
    (hdR.1 (idealOfIdealSheaf_subset M hDU hPL I x htJ)) ht0 hsp
  subst hfy
  obtain ⟨t', ht'J, -, ht'eq⟩ := exists_span_idealOfIdealSheaf_eq_span_singleton M f U0 hU0 hDU hPL I hf y'
  have hJQ : M.idealOfIdealSheaf I (M.stalkSubalgebra (f.base y')) ⊆ span ((birationalModel M f U0 hU0).stalkSubalgebra y') {t'} := fun z hz => by
    rw [← ht'eq]; exact Submodule.subset_span hz
  have hQ := isLocalSubalgebra_stalkSubalgebra (birationalModel M f U0 hU0) hPL y'
  have hJQt := subset_span_singleton_of_dominates hQ hdy ht'J htJ ht0 hJQ hJR'
  have hTQ := adjoin_div_le_of_subset_span_singleton (birationalModel_dominates M f U0 hU0 y').1 ht0 hJQt
  exact ⟨y', (eq_of_mem_spec_of_le_of_dominates hspec hTQ hdy hQ).symm⟩

end
end DominatingModel
end Desingularization.SemistableReduction.BlowupModels
