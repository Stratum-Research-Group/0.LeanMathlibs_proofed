import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CenterAndDivisorValuations
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.InvariantFibers
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

theorem mem_fiber_block {k : Type u} [Field k] {p : ℕ} (hBK : blockCoeff k p) (hDP : deckPoints k p) (hL : lInftyDist.{u}) :
    BlockFiber k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha'
    heq r c h
  have : CompleteSpace P := TaylorPoints.completeSpace_of_sphericallyComplete hP.sph
  have : CompleteSpace E'.Q := TaylorPoints.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨δ, hδ, hxa⟩ := hDP K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' a a' ha ha' heq
  have hM : ∀ s, (h s : K) ∈ S.M := fun s => by rw [← Y.M_eq, ← hBC''.1]; exact (h s).2
  set h₀ : Fin r → S.M := fun s => ⟨h s, hM s⟩
  set f : (valuationVector n j →₀ ℕ) → Fin r → L.O := fun I s => chartLiftValuationSubring (L := L) (CenterValuation S hj h₀ I s)
  set f' : (valuationVector n j →₀ ℕ) → Fin r → L.O := fun I s => chartLiftValuationSubring (L := L) (DivisorValuation S hj hδ.1 h₀ I s)
  have hf : ∀ I s, (f I s : series n P) = chartLift hj (coordinateValuation hj (S.Φ (h₀ s)) I) := fun I s => rfl
  have hA := hBK K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y E' S'' hBC'' a ha r c h h₀ f
    (fun s => rfl) hf
  have hA' := hBK K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y E' S'' hBC'' a' ha' r c h h₀ f
    (fun s => rfl) hf
  have hx : ∀ I s, Y.coordinate E' a (f I s) = psi Y E' ha (CenterValuation S hj h₀ I s) := fun I s =>
    eval_subst_point Y E' ha _ _ (CenterValuation S hj h₀ I s).2 rfl
  have hx' : ∀ I s, Y.coordinate E' a' (f I s) = psi Y E' ha (DivisorValuation S hj hδ.1 h₀ I s) := fun I s => by
    rw [hxa (CenterValuation S hj h₀ I s).1 (f I s) (f' I s) (CenterValuation S hj h₀ I s).2 rfl rfl]
    exact eval_subst_point Y E' ha _ _ (DivisorValuation S hj hδ.1 h₀ I s).2 rfl
  have key := supNorm_bound_succ Y E' ha hL hδ h₀ c
  have hle : ∀ ρ, 0 ≤ ρ → (blockBound S'' hj a c h ≤ ρ ↔ blockBound S'' hj a' c h ≤ ρ) := fun ρ hρ => by
    rw [hA ρ hρ, hA' ρ hρ]; simp_rw [hx, hx']; exact key ρ
  exact le_antisymm ((hle _ (supNorm_nonneg _)).2 le_rfl) ((hle _ (supNorm_nonneg _)).1 le_rfl)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
