import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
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

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair (V : PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) (jj : ℕ) where
  F : EquivariantBoundaryVariety Λ K jj
  Fb : EquivariantBoundaryVariety kb Kb jj
  ch : Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
  snc : ∀ R ∈ F.X, IsSncAt (pullback F.X F.π) R
  sncb : ∀ R ∈ Fb.X, IsSncAt (pullback Fb.X Fb.π) R
  chR : ∀ D ∈ ch, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R ∧ spec D.R ⊆ F.X ∧
    ∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}
  chRb : ∀ D ∈ ch, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb ∧ spec D.Rb ⊆ Fb.X ∧
    ∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}
  cov : ∀ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R → ∃ D ∈ ch, R ∈ spec D.R
  covb : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∃ D ∈ ch, R ∈ spec D.Rb
  indep : ∀ D ∈ ch, ∀ D' ∈ ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb), D.Corresponds V P τP →
    (∃ j, D'.IsChartLift V P j) → (∃ τ, D'.IsChartForm V τP τ) → D'.Corresponds V P τP

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair.Corresponds {V : PerfectCompleteValuation p O} {jj : ℕ} (T : CompletionTiltPair V Λ K kb Kb t jj) (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb) :
    Prop := ∃ D ∈ T.ch, D.Corresponds V P τP

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair.InClosedBall {V : PerfectCompleteValuation p O} {jj : ℕ} (T : CompletionTiltPair V Λ K kb Kb t jj) (P Q : UntiltPoint V Λ K t) (r : ℝ) : Prop :=
  ∃ D ∈ T.ch, ∃ j j', D.IsChartLift V P j ∧ D.IsChartLift V Q j' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V D.C j j' ∧ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V D.C j j' : ℝ) ≤ r

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair.IsUniformizerNorm {V : PerfectCompleteValuation p O} {jj : ℕ} (T : CompletionTiltPair V Λ K kb Kb t jj) (P : UntiltPoint V Λ K t) (r : ℝ) : Prop :=
  ∃ D ∈ T.ch, ∃ j, D.IsChartLift V P j ∧ r = untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair.IsRationalIdealNormOnFrame {V : PerfectCompleteValuation p O} {jj : ℕ} (T : CompletionTiltPair V Λ K kb Kb t jj) (O' : PointSpace Λ K) (G : UntiltPoint V Λ K t → ℝ) : Prop :=
  ∃ (d : ℕ) (J : IdealSheaf Λ K), 0 < d ∧ IsCoherentIdeal O' J ∧ IsCosupportedIn O' J (pullback T.F.X T.F.π) ∧
    ∀ (P : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), P.LiesOver w → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' → G P ^ d = idealNorm O' J w

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn {V : PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}
    (W : PointSpace Λ K) (P : UntiltPoint V Λ K t) (R : Subalgebra Λ K) : Prop :=
  R ∈ W ∧ ∃ w : LocalSeminorm Λ K, P.LiesOver w ∧ w.IsCentredAt R
def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
    (W : PointSpace kb Kb) (τP : TiltPoint V kb Kb) (R : Subalgebra kb Kb) : Prop :=
  R ∈ W ∧ ∃ w : LocalSeminorm kb Kb, τP.LiesOver w ∧ w.IsCentredAt R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscUntilt {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j j' : S →+* WittVector p O) (ρ : Fin n → ℝ) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j j' ∧ ∀ i, (untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) : ℝ) < ρ i * untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))
def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.InOpenPolydiscTilt {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ τ' : S →+* O) (ρ : Fin n → ℝ) : Prop :=
  TiltUniformlyNear V τ τ' ∧ ∀ i, (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) < ρ i * V.v (τ (C.logFactor i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CompletionTiltPair.IsConstantOnPolydiscs {V : PerfectCompleteValuation p O} {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : CompletionTiltPair V Λ K kb Kb t jj)
    (O' : PointSpace Λ K) (Ob : PointSpace kb Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf kb Kb) : Prop :=
  ∀ D ∈ T.ch, ∃ (r₀ : ℕ) (γ : Fin D.n → ℕ) (I : Finset (Fin D.n)), 2 * I.card + 1 ≤ r₀ ∧
    (∀ i, D.C.α i = r₀ * γ i) ∧ (∀ i ∈ D.C.xs, 1 ≤ γ i) ∧
    (∀ (P Q : UntiltPoint V Λ K t) (j j' : D.S →+* WittVector p O) (w w' : LocalSeminorm Λ K), D.IsChartLift V P j → D.IsChartLift V Q j' →
      P.LiesOver w → Q.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' →
      InOpenPolydiscUntilt (V := V) D.C j j' (fun i => if i ∈ I then (untiltNorm V (j (D.C.definingEquation p)) (j (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      idealNorm O' J w' = idealNorm O' J w) ∧
    (∀ (τP τQ : TiltPoint V kb Kb) (τ τ' : D.S →+* O) (w w' : LocalSeminorm kb Kb), D.IsChartForm V τP τ → D.IsChartForm V τQ τ' →
      τP.LiesOver w → τQ.LiesOver w' → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob →
      InOpenPolydiscTilt (V := V) D.C τ τ' (fun i => if i ∈ I then (V.v (τ (∏ l, D.C.coord l ^ γ l)) : ℝ) else 1) →
      idealNorm Ob Jb w' = idealNorm Ob Jb w)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
