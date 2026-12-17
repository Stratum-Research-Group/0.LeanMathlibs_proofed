import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominatedPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} {r₀ : ℕ} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower.RadiusTorsorFrame T i r₀) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
  {nb : ℕ} {tb : Fin nb → k} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isTorsorStableOn_congr {W : PointSpace k D.K₂} {J J' : IdealSheaf k D.K₂} (h : RadiusTorsorTower.IsTorsorStableOn D V tb W J) (he : ∀ R ∈ W, J R = J' R) :
    RadiusTorsorTower.IsTorsorStableOn D V tb W J' := by
  refine ⟨isIdealSheaf_congr h.1 he, isInvariantIdealSheaf_congr h.2.1 he, isCosupportedIn_congr h.2.2.1 he, fun P hP Q hm => ?_⟩
  rw [← TorusFrameHypotheses.untiltIdealNorm_congr he, ← TorusFrameHypotheses.untiltIdealNorm_congr he]
  exact h.2.2.2 P hP Q hm
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.preservedByLogStepAtEveryLevel_of_stablePullbackToOpen (hFN : FiniteNormalization k) (hEK : RadiusTorsorAtLevel.EquivariancePreservedOnRadiusTorsors k p κ red sb tb φ) (hStablePullbackToOpenOfModel : StablePullbackToOpenOfModel k p κ red sb tb φ) : PreservedByLogStepAtEveryLevel k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hBO i r₀ D I hI Vb W W' I₁ J Dx hlev hts
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have := faithfulSMul_field D
  have hFl : FaithfulSMul k (T.Kf i) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h2 := FaithfulSMul.algebraMap_injective k D.K₂
    rw [IsScalarTower.algebraMap_eq k (T.Kf i) D.K₂] at h2
    intro a b hab
    exact h2 (by rw [RingHom.comp_apply, RingHom.comp_apply, hab])
  have hEKX := hEK hBR K O V B T hG hGV hBO i r₀ D hGV.1
  have ht1 := radiusHypothesisPersists_of_chartAxioms D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb) (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (ModelAxioms.idealSheafProperties k) (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k)
    (dimAddPDegreeDescendsAllFrames_of_finiteNormalization k p κ red sb tb φ hFN hBR D.K₂ (i + 1) D.X2.F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 D.X2))
  obtain ⟨hLO, hWH, hUU, hst⟩ := hlev
  obtain ⟨hI₁st, hW'o, hW'inv, hW'snc, -, -, -⟩ := hts
  have hWH' := ht1 hGV.1 hEKX W W' (pullback Vb (RadiusTorsorTower.radiusVarIdeal D)) I₁ r₀ hWH (Or.inl ⟨hI₁st, hW'o⟩) hW'inv hW'snc
  refine ⟨⟨hWH'.1, hW'inv, hW'snc, hWH'.2.2.2.1⟩, fun mm hLS hsnc'' => ?_⟩
  obtain ⟨hmI, hmInv, hmMono, -⟩ := hLS
  obtain ⟨Wm', hWm', hW'Wm'⟩ := hWH'.1
  obtain ⟨Wm, hWm, hWWm⟩ := hWH.1
  have hvarW : ∀ R ∈ W, IsNormalVariety W ∧ LiesOver W D.X2.F.X := fun R hR =>
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWWm ⟨R, hR⟩
  have hvarW' : ∀ R ∈ W', IsNormalVariety W' := fun R hR =>
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm' hW'Wm' ⟨R, hR⟩).1
  have hvar'' : ∀ R ∈ normalizedBlowup W' mm, IsNormalVariety (normalizedBlowup W' mm) := fun R hR => by
    obtain ⟨R', hR', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR
    exact ((ModelAxioms.normalizedBlowupProperties k).var (hvarW' R' hR') hmI).1
  have hinv'' : D.X2.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W' mm) := by
    by_cases hne : W'.Nonempty
    · obtain ⟨R', hR'⟩ := hne
      exact ((ModelAxioms.normalizedBlowupProperties k).var (hvarW' R' hR') hmI).2.2.2 _ hW'inv hmInv
    · rw [normalizedBlowup_eq_empty hne]; exact fun _ h => h.elim
  have hWH'' := ht1 hGV.1 hEKX W' (normalizedBlowup W' mm) (pullback W (pullback Vb (RadiusTorsorTower.radiusVarIdeal D))) mm r₀ hWH'
    (Or.inr ⟨mm, hmI, hmInv, hmMono, rfl⟩) hinv'' hsnc''
  have hdW : ∀ S ∈ normalizedBlowup W' mm, ∃ R' ∈ W', Dominates S R' ∧ ∃ R ∈ W, Dominates R' R := fun S h => by
    obtain ⟨R', hR', hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup h
    obtain ⟨R, hR, hd2⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup (hW'o.1 hR')
    exact ⟨R', hR', hd, R, hR, hd2⟩
  have hloc'' : ∀ S ∈ normalizedBlowup W' mm, IsLocalSubalgebra S := fun S h => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (hvar'' S h) h
  have h0 : ∀ S, (∃ R₀ ∈ Vb, Dominates S R₀) → pullback Vb (RadiusTorsorTower.radiusVarIdeal D) S = spanIn S {D.Tt} :=
    fun S hS => pullback_eq_spanIn_singleton_of_forall_eq (fun R _ => rfl) hS
  have h1 : ∀ S, (∃ R ∈ W, Dominates S R) → pullback W (pullback Vb (RadiusTorsorTower.radiusVarIdeal D)) S = spanIn S {D.Tt} :=
    fun S hS => pullback_eq_spanIn_singleton_of_forall_eq (fun R hR => h0 R (hLO R hR)) hS
  have h2 : ∀ S, (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W (pullback Vb (RadiusTorsorTower.radiusVarIdeal D))) S = spanIn S {D.Tt} :=
    fun S hS => pullback_eq_spanIn_singleton_of_forall_eq (fun R' hR' => h1 R' (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup (hW'o.1 hR'))) hS
  have hbelow : ∀ S ∈ normalizedBlowup W' mm, ∃ R ∈ W, Dominates S R ∧ ∃ R₀ ∈ Vb, Dominates R R₀ ∧
      ∃ R₁ ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R₀) R₁ := fun S h => by
    obtain ⟨R', hR', hd, R, hR, hd2⟩ := hdW S h
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isOpenSubspace hWWm hst.1 hR
    obtain ⟨R₀, hR₀, hd0, R₁, hR₁, hd1⟩ := exists_dominated_of_ne_zero_mem_pullback_pullToExtension hf hf0
    exact ⟨R, hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd hd2, R₀, hR₀, hd0, R₁, hR₁, hd1⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro S h
    obtain ⟨R, -, hd, R₀, hR₀, hd0, -⟩ := hbelow S h
    exact ⟨R₀, hR₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd hd0⟩
  · refine windowHypotheses_congr hWH'' (fun S h => ?_)
    obtain ⟨R', hR', hd, -⟩ := hdW S h
    obtain ⟨R, -, hdR, R₀, hR₀, hd0, -⟩ := hbelow S h
    rw [h2 S ⟨R', hR', hd⟩, h0 S ⟨R₀, hR₀, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hdR hd0⟩]
  · intro S h
    obtain ⟨R, hR, hd, R₀, -, hd0, R₁, hR₁, hd1⟩ := hbelow S h
    obtain ⟨f, hf, hu⟩ := hUU R hR
    refine ⟨f, ?_, isUnit_of_dominates hd hu⟩
    have hlocR : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (hvarW R hR).1 hR
    rw [TorusFrameDescent.pullToExtension_eq_spanIn_of_dominates (ModelAxioms.varietyProperties k) (T.X' i).F.var hd (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase (hloc'' S h)) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase hlocR) hR₁
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_comapBase hd0) hd1), hf, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_spanIn_of_le hd.1]
  · have hSUi := hStablePullbackToOpenOfModel hBR K O V B T hG hGV hBO i r₀ D I hI (normalizedBlowup W' mm) hWH''.1 hWH''.2.2.2.1
    refine isTorsorStableOn_congr D V hSUi (fun S h => ?_)
    obtain ⟨R, -, hd, R₀, hR₀, hd0, R₁, hR₁, hd1⟩ := hbelow S h
    have hSR₀ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans hd hd0
    have hlS := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase (K := T.Kf i) (hloc'' S h)
    show pullback (normalizedBlowup W' mm) (pullToExtension (T.X' i).F.X I) S = pullback Vb (pullToExtension (T.X' i).F.X I) S
    rw [pullback_pullToExtension_eq (ModelAxioms.varietyProperties k) (T.X' i).F.var hlS h (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_refl S) hR₁
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_comapBase hSR₀) hd1)]
    exact (pullback_pullToExtension_eq (ModelAxioms.varietyProperties k) (T.X' i).F.var hlS hR₀ hSR₀ hR₁ hd1).symm
  · intro J' hP S h
    obtain ⟨R', hR', hd, R, hR, hd2⟩ := hdW S h
    exact isPrincipalAt_pullback_of_dominates (ModelAxioms.idealSheafProperties k) (hvarW R hR).1 hR (hloc'' S h)
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (hvarW' R' hR') hR') hd2 hd (hP R' hR')
  · intro J' hP S h
    obtain ⟨R, hR, hd, -⟩ := hbelow S h
    obtain ⟨Rx, hRx, hdx⟩ := (hvarW R hR).2 R hR
    exact isPrincipalAt_pullback_of_dominates (ModelAxioms.idealSheafProperties k) D.X2.F.var hRx (hloc'' S h)
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.isLocalSubalgebra_of_mem (ModelAxioms.chartAxioms k) (ModelAxioms.varietyProperties k) (hvarW R hR).1 hR) hdx hd (hP R hR)
  · rintro w₂ hw ⟨R', hR', hc⟩
    have hcos : IsCosupportedIn W' mm (pullback D.X2.F.X D.X2.F.π) := fun R hR => by
      obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero_of_isOpenSubspace hW'Wm' hmI hR
      rw [hmMono R hR] at hf
      obtain ⟨g, ⟨hgm, hgM⟩, -⟩ := exists_ne_zero_of_mem_spanIn_ne_zero hf hf0
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination.subset_radicalIn_of_mem_boundaryMonoid hgm hgM
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hWm' hW'Wm' hW'inv ⟨hmI, hmInv, hcos⟩ hw.1 hR' hc
end

end LogStepPreservation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
