import Desingularization.SemistableReduction.SncBlowups.ClosureIdealProducts
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.UnitRadiusSncDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_oneIdeal (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : A.IsStable oneIdeal := by
  have hπ := (hSO A.K A.j A.F A.c).1
  rw [← powIdeal_zero A.F.π]
  exact ((hSO A.K A.j A.F A.c).2 _ _ hπ hπ).2.2 0

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_listProdClosureIdeal (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (l : List (Subalgebra k A.K))
    (h : ∀ ξ ∈ l, A.IsStable (closureIdeal ξ)) : A.IsStable (listProdClosureIdeal l) := by
  induction l with
  | nil => exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_oneIdeal hSO A
  | cons ξ l ih =>
    exact ((hSO A.K A.j A.F A.c).2 _ _ (h ξ (List.mem_cons_self ..))
      (ih fun ξ' h' => h ξ' (List.mem_cons_of_mem _ h'))).2.1

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_oneIdeal (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hMonomialIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π oneIdeal R := by
  obtain ⟨-, -, -, c4, c5, -⟩ := hMonomialIdeal A
  have hπ := c5 _ (hSO A.K A.j A.F A.c).1.1 R hR (A.pp R hR)
  rw [← powIdeal_zero A.F.π]
  exact (c4 R hR _ _ hπ hπ).2.2 0

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_listProdClosureIdeal (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hMonomialIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (l : List (Subalgebra k A.K))
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (h : ∀ ξ ∈ l, Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ) R) :
    Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (listProdClosureIdeal l) R := by
  induction l with
  | nil => exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isMonomialIdeal_oneIdeal hSO hMonomialIdeal A hR
  | cons ξ l ih =>
    exact ((hMonomialIdeal A).2.2.2.1 R hR _ _ (h ξ (List.mem_cons_self ..))
      (ih fun ξ' h' => h ξ' (List.mem_cons_of_mem _ h'))).1

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum
