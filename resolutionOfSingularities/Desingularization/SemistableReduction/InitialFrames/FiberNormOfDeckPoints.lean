import Desingularization.SemistableReduction.InitialFrames.FiberCoeffBounded
import Desingularization.SemistableReduction.InitialFrames.FiberNormEquality
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

theorem fiberNormEqOfTowerEvalEq_of_pointsDifferByDeck {k : Type u} [Field k] {p : ℕ} (hBK : BlockNormByCoefficients k p) (hDP : PointsDifferByDeck k p) (hL : NormEquivalenceTransferOfBounded.{u}) :
    FiberNormEqOfTowerEvalEq k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' S'' hBC'' a a' ha ha'
    heq r c h
  have : CompleteSpace P := RestrictedSeries.completeSpace_of_sphericallyComplete hP.sph
  have : CompleteSpace E'.Q := RestrictedSeries.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨δ, hδ, hxa⟩ := hDP K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst hκ hdeck E L Y E' a a' ha ha' heq
  have hM : ∀ s, (h s : K) ∈ S.M := fun s => by rw [← Y.M_eq, ← hBC''.1]; exact (h s).2
  set h₀ : Fin r → S.M := fun s => ⟨h s, hM s⟩
  set f : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O := fun I s => extendVarsRingHom (L := L) (fiberCoeffBounded S hj h₀ I s)
  set f' : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O := fun I s => extendVarsRingHom (L := L) (fiberCoeffComp S hj hδ.1 h₀ I s)
  have hf : ∀ I s, (f I s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = extendVars hj (frameCoeff hj (S.Φ (h₀ s)) I) := fun I s => rfl
  have hA := hBK K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y E' S'' hBC'' a ha r c h h₀ f
    (fun s => rfl) hf
  have hA' := hBK K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y E' S'' hBC'' a' ha' r c h h₀ f
    (fun s => rfl) hf
  have hx : ∀ I s, Y.taylorPoint E' a (f I s) = evalExtendVarsRingHom Y E' ha (fiberCoeffBounded S hj h₀ I s) := fun I s =>
    taylorPoint_eq_evalExtendVarsRingHom Y E' ha _ _ (fiberCoeffBounded S hj h₀ I s).2 rfl
  have hx' : ∀ I s, Y.taylorPoint E' a' (f I s) = evalExtendVarsRingHom Y E' ha (fiberCoeffComp S hj hδ.1 h₀ I s) := fun I s => by
    rw [hxa (fiberCoeffBounded S hj h₀ I s).1 (f I s) (f' I s) (fiberCoeffBounded S hj h₀ I s).2 rfl rfl]
    exact taylorPoint_eq_evalExtendVarsRingHom Y E' ha _ _ (fiberCoeffComp S hj hδ.1 h₀ I s).2 rfl
  have key := norm_sum_evalExtendVars_fiberCoeff_le_iff Y E' ha hL hδ h₀ c
  have hle : ∀ ρ, 0 ≤ ρ → (fiberCombinationSupNorm S'' hj a c h ≤ ρ ↔ fiberCombinationSupNorm S'' hj a' c h ≤ ρ) := fun ρ hρ => by
    rw [hA ρ hρ, hA' ρ hρ]; simp_rw [hx, hx']; exact key ρ
  exact le_antisymm ((hle _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl) ((hle _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl)

end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
