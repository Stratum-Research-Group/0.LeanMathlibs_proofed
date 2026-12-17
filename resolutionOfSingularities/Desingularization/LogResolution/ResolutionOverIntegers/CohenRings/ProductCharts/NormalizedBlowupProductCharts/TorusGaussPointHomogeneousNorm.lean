import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftsOfBoundaryTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncOfProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussPoint

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.AgreeOnHomogeneous {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} (G : TorusGrading k K jj) (w w' : LocalSeminorm k K) : Prop :=
  ∀ l g, g ∈ G.pc l → (g ∈ w.R ↔ g ∈ w'.R) ∧ w'.v g = w.v g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.ExistsTorusGaussPoint : Prop := ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (jj : ℕ) (F : EquivariantBoundaryVariety k K jj)
  (Ach : Subalgebra k K) (w : LocalSeminorm k K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → F.G.IsHomogeneous Ach → spec Ach ⊆ F.X → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) →
  ∃ γ : LocalSeminorm k K, γ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F (spec Ach) ∧ AgreeOnHomogeneous F.G w γ ∧
    (∀ Rc ∈ spec Ach, w.IsCentredAt Rc → ∃ R' ∈ spec Ach, γ.IsCentredAt R' ∧ Rc ≤ R' ∧ (1 : K) ∉ pullback F.X F.π R') ∧
    ∀ (L : Finset (Fin jj → ℤ)) (fl : (Fin jj → ℤ) → K), (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ F.G.pc l) →
      ∀ l ∈ L, w.v (fl l) ≤ γ.v (∑ l' ∈ L, fl l')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.IsTiltFrameLift {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
    {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t} (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (wb : LocalSeminorm kb yy.tiltData.Kb) (ζ : yy.A.Point)
    (z : TubeTiltPoint Vp yy.A) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) : Prop :=
  ζ ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 ζ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction yy.ib z.1 τ ∧ τ.LiesOver wb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.LiftNormEqOfAgreeOnHomogeneous : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
  ∀ w w' : LocalSeminorm kb yy.tiltData.Kb, w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X → w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X →
    AgreeOnHomogeneous yy.tiltData.T.Fb.G w w' →
    (∃ Rc R', w.IsCentredAt Rc ∧ w'.IsCentredAt R' ∧ Rc ∈ yy.tiltData.T.Fb.X ∧ (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Rc ∧
      Rc ≤ R' ∧ R' ∈ yy.tiltData.T.Fb.X ∧ (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R') →
    ∃ (ζ ζ' : yy.A.Point) (z z' : TubeTiltPoint Vp yy.A) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb),
      IsTiltFrameLift yy w ζ z τ ∧ IsTiltFrameLift yy w' ζ' z' τ' ∧ yy.A.idealNorm I' ζ = yy.A.idealNorm I' ζ'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.toFun_le_idealNorm_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {X : PointSpace k K}
    (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {Ach : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach) (hAX : spec Ach ⊆ X)
    {γ : LocalSeminorm k K} {R : Subalgebra k K} (hR : R ∈ spec Ach) (hc : γ.IsCentredAt R) {f : K} (hf : f ∈ J R) :
    γ.v f ≤ idealNorm X J γ := by
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).2 (algebraMap k K).injective
  obtain ⟨S, hSf, hSA, ⟨g0, hg0S, -⟩, hS⟩ := hJ Ach hA hAX
  have hAR : Ach ≤ R := by
    obtain ⟨q, -, rfl⟩ := hR
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  exact ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties k).norm hX (hAX hR) hc hSf ⟨g0, hg0S⟩ (fun x hx => hAR (hSA hx)) (hS R hR)).2 f hf

end TorusGaussPoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.homogeneousComponentNormLe_of_existsTorusGaussPoint (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.ExistsTorusGaussPoint.{u}) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.LiftNormEqOfAgreeOnHomogeneous.{u}) : BallRepresentatives.HomogeneousComponentNormLe.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hI J d hd hJ _hcos hyp
    Ach L fl w hA hAinv hAX hfl hsum hw
  obtain ⟨γ, hγ, hag, hcen, hbound⟩ := hG kb yy.tiltData.Kb _ yy.tiltData.T.Fb Ach w hA hAinv hAX hw
  have htube : ∀ u ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb (spec Ach), u ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.Fb yy.tiltData.T.Fb.X := by
    rintro u ⟨h1, h2, R, ⟨hR, hRZ⟩, hc⟩
    exact ⟨h1, h2, R, ⟨hAX hR, hRZ⟩, hc⟩
  obtain ⟨ζ, ζ', z, z', τ, τ', ⟨h1, h2, h3, h4⟩, ⟨h1', h2', h3', h4'⟩, heq⟩ :=
    hL p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hI w γ (htube w hw) (htube γ hγ) hag (by
      obtain ⟨-, -, Rc, ⟨hRcA, hRcZ⟩, hcw⟩ := hw
      obtain ⟨R', hR'A, hc', hle, hR'Z⟩ := hcen Rc hRcA hcw
      exact ⟨Rc, R', hcw, hc', hAX hRcA, hRcZ, hle, hAX hR'A, hR'Z⟩)
  have e1 := hyp ζ z τ w h1 h2 h3 h4
  have e2 := hyp ζ' z' τ' γ h1' h2' h3' h4'
  have hJJ : idealNorm yy.tiltData.T.Fb.X J w = idealNorm yy.tiltData.T.Fb.X J γ := by rw [← e1, ← e2, heq]
  intro l hl
  obtain ⟨-, -, R, ⟨hR, -⟩, hc⟩ := hγ
  calc w.v (fl l) ≤ γ.v (∑ l' ∈ L, fl l') := hbound L fl hfl l hl
    _ ≤ idealNorm yy.tiltData.T.Fb.X J γ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.toFun_le_idealNorm_of_mem yy.tiltData.T.Fb.var hJ hA hAX hR hc (hsum R hR)
    _ = idealNorm yy.tiltData.T.Fb.X J w := hJJ.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
