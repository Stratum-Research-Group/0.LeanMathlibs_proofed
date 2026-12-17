import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesSpecialization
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

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K t) (T : Finset K) : ℝ := ⨆ f ∈ T, P.seminorm f
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm {V : PerfectCompleteValuation p O} (τP : TiltPoint V kb Kb) (T : Finset Kb) : ℝ := ⨆ f ∈ T, τP.seminorm f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart.IsMatchedWithPolyCondition (V : PerfectCompleteValuation p O) (t : Fin m → Λ) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) : Prop :=
  (∀ f ∈ T, f ∈ D.R) ∧ (∀ f ∈ Tb, f ∈ D.Rb) ∧ (∃ f ∈ T, f ≠ 0) ∧ (∃ f ∈ Tb, f ≠ 0) ∧
  (∃ m : ℕ, ∃ c : T → K, ((D.πR : K)) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ D.R) ∧
  (∃ m : ℕ, ∃ c : Tb → Kb, ((D.πRb : Kb)) ^ m = ∑ f : Tb, c f * f ∧ ∀ f, c f ∈ D.Rb) ∧
  (∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb), D.Corresponds V P τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm P T = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb) ∧
  ∃ (r₀ : ℕ) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n)), 2 * I.card + 1 ≤ r₀ ∧
    (∀ i, D.C.α i = r₀ * γ i) ∧ (∀ i ∈ D.C.xs, 1 ≤ γ i) ∧
    (∀ (P Q : UntiltPoint V Λ K t) (j j' : D.S →+* WittVector p O), D.IsChartLift V P j → D.IsChartLift V Q j' →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm Q T = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltMaxNorm P T) ∧
    (∀ (τP τQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) (τ τ' : D.S →+* O), D.IsChartForm V τP τ → D.IsChartForm V τQ τ' →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscTilt (V := V) D.C τ τ' (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τQ Tb = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.tiltMaxNorm τP Tb)
end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SncAtCenterIffTiltSncOnChart (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → spec D.R ⊆ F.X → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → spec D.Rb ⊆ Fb.X → Function.Surjective red → IsReductionCompatible V red D →
    (∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}) →
    (∀ R ∈ spec D.R, IsSncAt (pullback F.X F.π) R) → (∀ R ∈ spec D.Rb, IsSncAt (pullback Fb.X Fb.π) R) →
    D.IsMatchedWithPolyCondition V t T Tb →
    ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb),
      D.Corresponds V P τP →
      IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R' => spanIn R' (T : Set K))) P R →
      IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Tb : Set Kb))) τP Rb →
      (IsSncAt (pullback F.X F.π) R ↔ IsSncAt (pullback Fb.X Fb.π) Rb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
