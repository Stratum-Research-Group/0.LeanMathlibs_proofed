import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorPullUp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace UntiltRestriction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestriction.untiltFieldNorm_cast {a b : WittVector p O} (h : a = b) (y : UntiltField Vp b) :
    untiltFieldNorm Vp a (cast (congrArg (UntiltField Vp) h.symm) y) = untiltFieldNorm Vp b y := by
  subst h
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestriction.seminorm_eq_of_untiltRestrictsTo {P : UntiltPoint Vp Λ K t} {P' : UntiltPoint Vp Λ K₂ t} (h : UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) P' P) (x : K) :
    P.seminorm x = P'.seminorm (algebraMap K K₂ x) := by
  obtain ⟨hξ, hR, hη⟩ := h
  unfold UntiltPoint.seminorm
  by_cases hx : x ∈ P.R
  · have hx' : algebraMap K K₂ x ∈ P'.R := by
      rw [hR] at hx
      exact hx
    rw [dif_pos hx, dif_pos hx', hη x hx hx', untiltFieldNorm_cast hξ]
    rfl
  · have hx' : algebraMap K K₂ x ∉ P'.R := by
      rw [hR] at hx
      exact hx
    rw [dif_neg hx, dif_neg hx']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestriction.isCenter_of_untiltRestrictsTo_of_dominates {P : UntiltPoint Vp Λ K t} {P' : UntiltPoint Vp Λ K₂ t} (h : UntiltRestrictsTo (IsScalarTower.toAlgHom Λ K K₂) P' P)
    {R' : Subalgebra Λ K₂} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R') {R₀ : Subalgebra Λ K} (hd : Dominates (comapBase (K := K) R') R₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨-, hR, -⟩ := h
    rw [hR]
    exact (Subalgebra.mem_comap _ _ _).2 (hc.1 (TorusFrameDescent.mem_comapBase.1 (hd.1 hf)))
  · have hf' : algebraMap K K₂ f ∈ R' := TorusFrameDescent.mem_comapBase.1 (hd.1 hf)
    obtain ⟨h1, h2⟩ := hc.2 _ hf'
    rw [seminorm_eq_of_untiltRestrictsTo h f]
    refine ⟨h1, ?_⟩
    rw [h2]
    constructor
    · intro hn hu
      exact hn (TorusFrameDescent.isUnitIn_comapBase_iff.1 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩)
    · intro hn hu
      exact (hd.2 ⟨hf, hn⟩).2 (TorusFrameDescent.isUnitIn_comapBase_iff.2 hu)

end
end UntiltRestriction

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.boundaryNormEqOfUntiltRestrictsTo : BoundaryNormEqOfUntiltRestrictsTo Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ O _ _ _ Vp P P' hprem hTo _ _ hres _ hP'
  have hB : FrobeniusLiftBase Λ p κ red s t φ := hprem.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  haveI : IsDomain Λ := hB.isDomain
  haveI : IsNoetherianRing Λ := hB.isNoetherianRing_of_frobeniusLiftBase
  haveI : CharZero Λ := hB.charZero
  haveI : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) := ⟨BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN⟩
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hcy : UntiltFieldIsValued Vp := hprem.2.2.2.2.1
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hX2v : IsNormalVariety F₂.X := (hM.var (hM.self F₂).1).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hπI : IsCoherentIdeal F.X F.π := (hM.self F).2.1
  obtain ⟨R', hR', hcR'⟩ := hP'.1.2.2.1
  obtain ⟨A, m₁, m₂, hD, R₀, hR₀, hd, e⟩ := UntiltRestriction.exists_dominated_point_pullToExtension_eq_spanIn hTo (pullback F.X F.π) hR'
  have hR₀X : R₀ ∈ F.X := hD.2.2.1 hR₀
  have hπ1 : F.π R₀ = spanIn R₀ {m₁} := (hD.2.2.2.2.2.2.2 R₀ hR₀).1
  have hpull : pullback F.X F.π R₀ = F.π R₀ := hI.pull_self hXv hπI hR₀X
  have hm₁ : m₁ ∈ R₀ := (hI.at_pt hXo hπI hR₀X).1 (by rw [hπ1]; exact Submodule.subset_span rfl)
  have hπ2 : F₂.π R' = spanIn R' {algebraMap K K₂ m₁} := by
    rw [hTo.2.2.2.1 R' hR', e, hpull, hπ1, TorusFrameDescent.spanIn_image_spanIn R' hd.1, Set.image_singleton]
  have hcR₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := UntiltRestriction.isCenter_of_untiltRestrictsTo_of_dominates hres hcR' hd
  obtain ⟨w', hw'⟩ : ∃ w' : LocalSeminorm Λ K₂, P'.LiesOver w' := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hcy P', rfl, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : LocalSeminorm Λ K, P.LiesOver w := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hcy P, rfl, fun _ => rfl⟩
  rw [TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw', TorusFrameHypotheses.untiltIdealNorm_eq_idealNorm_of_liesOver hw]
  obtain ⟨g₂, hg₂, n₂⟩ := ((BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB).norm hX2v hR' ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw' R').1 hcR') (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (TorusFrameDescent.mem_comapBase.1 (hd.1 hm₁))) hπ2).1
  obtain ⟨g₁, hg₁, n₁⟩ := ((BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB).norm hXv hR₀X ((TorusFrameHypotheses.isCenter_iff_isCenteredAt_of_liesOver hw R₀).1 hcR₀) (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 hm₁) hπ1).1
  rw [Set.mem_singleton_iff.1 hg₂] at n₂
  rw [Set.mem_singleton_iff.1 hg₁] at n₁
  rw [n₂, n₁, hw'.2, hw.2, UntiltRestriction.seminorm_eq_of_untiltRestrictsTo hres]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
