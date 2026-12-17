import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

theorem effectiveDim_toNat_le_of_trdeg_le {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (n : ℕ)
    (h : Algebra.trdeg k K ≤ n) : G.effectiveDim.toNat ≤ n := by
  have hle : G.effectiveDim ≤ Algebra.trdeg k K := by
    unfold _root_.Desingularization.LogRegularModels.TorusGrading.effectiveDim
    exact trdeg_le_of_injective
      (IsScalarTower.toAlgHom k (IntermediateField.adjoin k (G.pc 0 : Set K)) K)
      Subtype.val_injective
  have hn : G.effectiveDim ≤ (n : Cardinal) := hle.trans h
  have hlt : G.effectiveDim < Cardinal.aleph0 := lt_of_le_of_lt hn (Cardinal.natCast_lt_aleph0 (n := n))
  have := (Cardinal.toNat_le_iff_le_of_lt_aleph0 hlt (Cardinal.natCast_lt_aleph0 (n := n))).2 hn
  simpa using this

theorem initialFrameTrivialChainProperty_of_localRefinementUpToDim (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (h : Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n) :
    Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n := by
  intro K _ _ F hpp htr
  let A : Desingularization.SemistableReduction.Cubes.LocalizedFrame k := ⟨K, 0, F, Desingularization.SemistableReduction.SchemeModels.trivialChain F, hpp⟩
  exact h A (Desingularization.SemistableReduction.SchemeModels.effectiveDim_toNat_le_of_trdeg_le F.G n htr)

end Desingularization.SemistableReduction.SchemeModels
