import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) (jj : ℕ)
    extends TiltPairWithReduction V Λ K kb Kb t jj where
  basis : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∀ O' : PointSpace Λ K, IsOpenSubspace O' F.X → R ∈ O' →
    ∃ D ∈ ch, R ∈ spec D.R ∧ spec D.R ⊆ O'
  basisb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∀ Ob : PointSpace kb Kb, IsOpenSubspace Ob Fb.X → R ∈ Ob →
    ∃ D ∈ ch, R ∈ spec D.Rb ∧ spec D.Rb ⊆ Ob

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis.IsRationalIdealNormOnTilt {V : PerfectCompleteValuation p O} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj) (Ob : PointSpace kb Kb) (G : TiltPoint V kb Kb → ℝ) : Prop :=
  ∃ (d : ℕ) (J : IdealSheaf kb Kb), 0 < d ∧ IsCoherentIdeal Ob J ∧ IsCosupportedIn Ob J (pullback T.Fb.X T.Fb.π) ∧
    ∀ (τP : TiltPoint V kb Kb) (w : LocalSeminorm kb Kb), τP.LiesOver w → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob → G τP ^ d = idealNorm Ob J w
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
