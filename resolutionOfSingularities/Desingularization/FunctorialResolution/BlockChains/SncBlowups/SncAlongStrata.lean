import Desingularization.SemistableReduction.SncBlowups.SncAlongStrata
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncBlowupLocalization
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.isStable_foldr_mulIdeal (hO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {b : Desingularization.LogRegularModels.IdealSheaf k A.K} :
    ∀ {L : List (Desingularization.LogRegularModels.IdealSheaf k A.K)}, (∀ J ∈ b :: L, A.IsStable J) → A.IsStable (L.foldr mulIdeal b)
  | [], h => h b (by simp)
  | a :: L, h => ((hO A.K A.j A.F A.c).2 a _ (h a (by simp))
      (isStable_foldr_mulIdeal hO A (L := L) fun J hJ => h J (by simp only [List.mem_cons] at hJ ⊢; tauto))).2.1

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.IsSncAlongStrataSet (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K)) :
    Prop :=
  _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsPrincipalSncOffLocus A φ E ∧ A.CodimLE m ∧ A.ExistsIdealSeeingOfSmaller m s ∧ D.Finite ∧
  ∀ ξ' ∈ D, (∃ r', s < r' ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ' r') ∧ ∀ R ∈ A.space, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (s : ℕ) (D : Set (Subalgebra k A.K)) : Set (Subalgebra k A.K) :=
  {ξ | (∃ r, s < r ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r) ∧ ξ ∉ D}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.finite_strataAboveRankNotIn (hF : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (s : ℕ)
    (D : Set (Subalgebra k A.K)) (hP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsSncOffLocus A φ E) : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D).Finite :=
  (hF A φ hP.phi (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.isRegularWithNormalCrossings_of_isSncOffLocus A hP)).2.1.subset (fun _ ⟨⟨r, _, h⟩, _⟩ => ⟨r, h⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.existsSncBlowupAboveRank_of_strataAboveRankNotIn_eq_empty (hO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) (m s : ℕ) (D : Set (Subalgebra k A.K))
    (hinv : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.IsSncAlongStrataSet A φ E m s D) (h0 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D = ∅) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.ExistsSncBlowupAboveRank A φ s := by
  have hv := hN.var A.F.var A.F.idl
  have heq : Desingularization.LogRegularModels.normalizedBlowup A.space A.F.π = A.space := hV.eq_of_over hv.1 A.F.var hv.2.1.1
    (fun R hR => ⟨R, (hN.of_princ A.F.var A.F.idl hR).2 (A.pp R hR), dominates_refl R⟩)
  refine ⟨A.F.π, (hO A.K A.j A.F A.c).1, fun R hR _ => by rw [heq]; exact hR, ?_⟩
  intro ξ r hsr hξ R hR hle
  rw [heq] at hR
  have hD : ξ ∈ D := by
    by_contra hn
    have h : ξ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupSncAboveStrata.strataAboveRankNotIn A φ s D := ⟨⟨r, hsr, hξ⟩, hn⟩
    rw [h0] at h
    exact h
  exact (isRegularWithNormalCrossings_congr (hI.pull_self A.F.var A.F.idl hR)).2 ((hinv.2.2.2.2 ξ hD).2 R hR hle)
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata
