import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.PullbackComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveValueTransport

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem spec_zariskiChart_subset (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (I.zc i).A ⊆ V := by
  intro R hR
  have h2 := (I.zc i).sub hR
  rw [I.FV_X] at h2
  exact h2

theorem frame_pullback_eq (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (R : Subalgebra Λ KV) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback I.FV.X I.FV.π R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback V (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R := by
  rw [I.FV_X, I.FV_π]

noncomputable def restrictedZariskiChart (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart (Λ := Λ) (K := KV) p (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) V where
  n := (I.zc i).n
  S := (I.zc i).S
  instCommRing := (I.zc i).instCommRing
  C := (I.zc i).C
  A := (I.zc i).A
  chart := (I.zc i).chart
  sub := spec_zariskiChart_subset I i
  xA := (I.zc i).xA
  fch := (I.zc i).fch
  hx := (I.zc i).hx
  pi := by
    intro R hR
    rw [← pullbackPullbackEq Λ KV F.X V F.π R (spec_zariskiChart_subset I i hR), ← frame_pullback_eq I R]
    exact (I.zc i).pi R hR

theorem isChartLift_restrictedZariskiChart (I : CorrespondenceData Vp Λ kb red F V Tv r₀ om) (i : I.D.ι) {P : UntiltPoint Vp Λ KV t}
    {j' : (I.zc i).S →+* WittVector p O} {τ₀ : Fin (I.zc i).n → O}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (I.zc i) (AlgHom.id Λ KV) P j' τ₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (restrictedZariskiChart I i) (AlgHom.id Λ KV) P j' τ₀ := h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveValueTransport
