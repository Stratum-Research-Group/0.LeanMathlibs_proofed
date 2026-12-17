import Desingularization.SemistableReduction.SncBlowups.StableSingularLocusIdeal
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.BadLocusIdeal
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableSingularLocusIdeal_of_jacobianFailureLocusIsStable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hCG : ClosureExtensionProperties k)
    (hS : SncLogCoordProperties k) (hJS : JacobianFailureLocusIsStable k) (hJC : JacobianCriterionIffCut k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hM : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal k := by
  intro A ξ hξX h1 hξt hcl
  obtain ⟨c, hc, hJξ, K', _, _, ρ, hρ, htr⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.exists_satisfiesJacobianCriterion_and_trdeg_eq_add hS hJC hV hM A hξX h1 hξt
  have hX := A.F.var
  have hξU : ξ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A := ⟨hξX, h1⟩
  have hξV : ξ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus A ξ c := ⟨hξU, fun _ => hJξ⟩
  have hUo := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isOpenSubspace_boundaryFreeLocus hV hI A
  have hUv : Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) := hV.openVar A.K (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) A.space hX hUo ⟨ξ, hξU⟩
  have hcomp := hI.compl hUv (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isOpenSubspace_jacobianGoodLocus hV hI A hξX hξt c) ⟨ξ, hξV⟩
  have hIdl : Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.badLocusIdeal A ξ c) := hcomp.1
  have hiff : ∀ R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A, (1 : A.K) ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.badLocusIdeal A ξ c R ↔ R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus A ξ c := hcomp.2.1
  obtain ⟨hbI, hbeq, -, -⟩ := hCG hX hUv hIdl
  refine ⟨c, Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.badLocusIdeal A ξ c), hc, hbI, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isStrictlyStable_extendByClosure_badLocusIdeal hV hI hS hJS hSt hM A hξX hξt hcl c, ?_, ?_⟩
  · rw [hbeq ξ hξU]
    exact (hiff ξ hξU).2 hξV
  · intro R hRX hRξ h1R hbR
    have hRU : R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A := ⟨hRX, h1R⟩
    rw [hbeq R hRU] at hbR
    have hJ := ((hiff R hRU).1 hbR).2 hRξ
    obtain ⟨affineChart, hA0, hRA0, -⟩ := hV.pt hX hRX
    have hess : IsEssentiallyFiniteType R := ⟨affineChart, hA0.1, hA0.2.1, hRA0⟩
    have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := (hV.gen hX hRX).2 ⟨hξX, hRξ⟩
    exact (hJC A.F.π ξ R ρ c hess hξR hρ h1R (A.F.reg R hRX h1R) htr).1 hJ

end Desingularization.SemistableReduction.SingularLocusIdeals
