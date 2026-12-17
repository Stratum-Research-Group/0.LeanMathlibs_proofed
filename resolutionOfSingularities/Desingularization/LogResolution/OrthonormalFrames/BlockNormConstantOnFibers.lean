import Desingularization.LogResolution.OrthonormalFrames.SeriesMapFiberCoefficient
import Desingularization.LogResolution.OrthonormalFrames.BlockOnFibers
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

theorem blockNormConstantOnFibers_of_blockNormEqCoeffNorm {k : Type u} [Field k] {p : ℕ} (hBK : BlockNormEqCoeffNorm k p) (hDP : SameFiberPointsDifferByDeckTransformation k p) (hL : SupNormEquivTransferOfBounded.{u}) :
    HasBlockNormConstantOnFibers k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' S'' hBC'' a a'
    ha ha' heq r c h
  have : CompleteSpace P := RestrictTaylor.completeSpace_of_sphericallyComplete hP.sph
  have : CompleteSpace E'.Q := RestrictTaylor.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨δ, hδ, hxa⟩ :=
    hDP K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst hκ hdeck E L Y E' a a' ha ha' heq
  have hM : ∀ s, (h s : K) ∈ S.M := fun s => by
    rw [← Y.M_eq, ← hBC''.1]
    exact (h s).2
  set h₀ : Fin r → S.M := fun s => ⟨h s, hM s⟩
  set f : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O := fun I s => baseToAllBounded (L := L) (seriesMapFiberCoeff S hj h₀ I s)
  set f' : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Fin r → L.O := fun I s => baseToAllBounded (L := L) (seriesMapFiberCoeffComp S hj hδ.1 h₀ I s)
  have hf : ∀ I s, (f I s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (fiberCoeff hj (S.Φ (h₀ s)) I) := fun I s => rfl
  have hA := hBK K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y E' S'' hBC'' a ha r c h h₀ f
    (fun s => rfl) hf
  have hA' := hBK K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y E' S'' hBC'' a' ha' r c h h₀ f
    (fun s => rfl) hf
  have hx : ∀ I s, Y.taylorPoint E' a (f I s) = evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeff S hj h₀ I s) := fun I s =>
    taylorPoint_eq_evalFlagTaylorBaseToAll Y E' ha _ _ (seriesMapFiberCoeff S hj h₀ I s).2 rfl
  have hx' : ∀ I s, Y.taylorPoint E' a' (f I s) = evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeffComp S hj hδ.1 h₀ I s) := fun I s => by
    rw [hxa (seriesMapFiberCoeff S hj h₀ I s).1 (f I s) (f' I s) (seriesMapFiberCoeff S hj h₀ I s).2 rfl rfl]
    exact taylorPoint_eq_evalFlagTaylorBaseToAll Y E' ha _ _ (seriesMapFiberCoeffComp S hj hδ.1 h₀ I s).2 rfl
  have key := norm_sum_fiberCoeffBounded_le_iff_fiberCoeffComp Y E' ha hL hδ h₀ c
  have hle : ∀ ρ, 0 ≤ ρ → (blockNorm S'' hj a c h ≤ ρ ↔ blockNorm S'' hj a' c h ≤ ρ) := fun ρ hρ => by
    rw [hA ρ hρ, hA' ρ hρ]
    simp_rw [hx, hx']
    exact key ρ
  exact le_antisymm ((hle _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl) ((hle _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).1 le_rfl)

end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
