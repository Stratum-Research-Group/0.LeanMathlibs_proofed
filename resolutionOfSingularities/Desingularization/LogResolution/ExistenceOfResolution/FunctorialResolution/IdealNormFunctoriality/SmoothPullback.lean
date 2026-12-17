import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {X Y : Scheme.{u}} (g : Y ⟶ X) (ρ : Spec (CommRingCat.of O) ⟶ Y)
    (I : X.IdealSheafData) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ (I.comap g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρ ≫ g) I := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt
  rw [Scheme.IdealSheafData.comap_comp]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.center_norm_smooth_pullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CenterNormSmoothPullback.{u} p := by
  intro s T hT V V' f hf hs B I hI O _ _ _ Vp ρ i
  obtain ⟨g, hg⟩ := hT.2 V V' f hf hs B I hI
  obtain ⟨hpb, -, -, hc, -⟩ := hg i
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm
  congr 1
  ext r
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    refine ⟨ρ' ≫ g i, ?_, ?_⟩
    · rw [Category.assoc, hpb.w, ← Category.assoc, hρ']
    · rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨hpb.lift σ ρ hσ, hpb.lift_snd _ _ _, ?_⟩
    rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, hpb.lift_fst]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
