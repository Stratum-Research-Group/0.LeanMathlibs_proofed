import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JacobianDescent
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem exists_extension {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : SplitsUniversallyAtPoints k p) (hTL : towerOfExtensions.{u} p) : ExistsLeaf k p := by
  intro j P _ _ _ T β β' i lam U hP hlam hββ hJ hFO _ hU hline
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hβ' : ∀ m, IsBounded (β' m) := fun m => (hββ m).1
  have hββ' : ∀ m, β m = subst (T.invariantDomain p T.r) (β' m) := fun m => (hββ m).2
  have hβ : ∀ m, IsBounded (β m) := fun m => by
    rw [hββ' m]
    obtain ⟨C, hC⟩ := hβ' m
    refine ⟨max C 0, fun I => ?_⟩
    have hW0 : ∀ l, constantCoeff (T.invariantDomain p T.r l) = 0 := wittSeries_constantCoeff hp T T.r
    exact Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation.norm_coeff_subst_le hW0 (wittSeries_isIntegral hp T T.r) (le_max_right _ _)
      (fun I => (hC I).trans (le_max_left _ _)) I
  obtain ⟨u, A, hG⟩ := descent hA hTL hP T hβ' hββ' hβ hJ hFO hlam hU hline T.r 0 (by omega)
  have hL := isLeaf_of_isAdmissible (fun m => series_constantCoeff hp T T.r 0 m) (fun m => (hU m).2) hG
  obtain ⟨d, hd, hvd, hdv⟩ := valuation_inv (p := p) T 0
  have hL' := exists_leaf_automorphism (fun m => unitSeries_constantCoeff T 0 m) (fun m => unitSeries_isIntegral T 0 m) (fun m => (hd m).2)
    (fun m => (hd m).1) hvd hdv hL
  have hW : T.invariantDomain p T.r = fun m => subst (T.v 0) (truncatedSeries p T 0 T.r m) := by
    funext m
    have h := wittSeries_series hp T T.r 0 m
    rw [Nat.zero_add] at h
    exact h
  exact ⟨_, _, hW ▸ hL'⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
