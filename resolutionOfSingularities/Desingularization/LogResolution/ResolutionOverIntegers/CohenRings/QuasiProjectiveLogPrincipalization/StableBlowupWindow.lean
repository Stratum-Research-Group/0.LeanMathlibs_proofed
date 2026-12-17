import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DominantNormalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

def IsCloseToTeichmuller (P : UntiltPoint Vp Λ K t) (m : K) (b : O) : Prop :=
  ∃ h : m ∈ P.R, (untiltFieldNorm Vp P.ξ (P.η ⟨m, h⟩ - algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
    (Ideal.Quotient.mk _ (WittVector.teichmuller p b))) : ℝ) < (Vp.v b : ℝ)

def InUnitBall (π : IdealSheaf Λ K) (W : PointSpace Λ K) (P Q : UntiltPoint Vp Λ K t) : Prop :=
  ∃ R ∈ W, InIntrinsicUnitBall π R P Q

def boundaryPoints {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (A : PointSpace Λ K) : Set (UntiltPoint Vp Λ K t) :=
  {P | P ∈ untiltTube F A ∧ untiltIdealNorm F.X F.π P < 1}

noncomputable def ballSupNorm {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (T I : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) : ℝ :=
  sSup {r | ∃ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false ∧
    r = untiltIdealNorm V I Q}
end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

abbrev UntiltPointRel (Vp : PerfectCompleteValuation p O) (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} (t : Fin m → Λ) :
    Type u := UntiltPoint Vp Λ K t → UntiltPoint Vp Λ K t → Prop

def IsMonomialRadiusMove {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (V : PointSpace Λ K) (T : IdealSheaf Λ K)
    (P Q : UntiltPoint Vp Λ K t) : Prop :=
  (om P Q ∨ InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal true) ∧
    Q ∈ boundaryPoints F V

def IsMonomialRadiusStable {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (A : PointSpace Λ K)
    (J : IdealSheaf Λ K) : Prop :=
  IsCoherentIdeal A J ∧ F.G.IsHomogeneousIdeal A J ∧ IsCosupportedIn A J (pullback F.X F.π) ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F A, ∀ Q, IsMonomialRadiusMove F om V T P Q → untiltIdealNorm A J Q = untiltIdealNorm A J P

def WindowHypotheses {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ) : Prop :=
  (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) ∧ (∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧ F.G.IsCoveredByHomogeneousCharts V ∧ eqv V ∧
    Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V T ∧
    (∀ R ∈ V, ∀ g, T R = spanIn R {g} → pullback F.X F.π R = spanIn R {g ^ r₀}) ∧
    ∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R → ∀ δ : ℕ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ → 4 * δ + 1 ≤ r₀

def ExistsStableIdealOfBallSup {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K)
    (T : IdealSheaf Λ K) : Prop :=
  ∀ I, stab V I → ∃ (D : ℕ) (J : IdealSheaf Λ K), 1 ≤ D ∧ IsMonomialRadiusStable F om V T V J ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V J P = ballSupNorm F V T I P ^ D

def ExistsStableIdealDominatingPower {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (V : PointSpace Λ K) (T : IdealSheaf Λ K) : Prop :=
  ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) →
    ∃ (D : ℕ) (J'' : IdealSheaf Λ K), 1 ≤ D ∧ IsMonomialRadiusStable F om V T V J'' ∧
      (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V J₁ P ^ D ≤ untiltIdealNorm V J'' P) ∧
      ∀ TTT : Set (UntiltPoint Vp Λ K t), TTT ⊆ boundaryPoints F V →
        (∀ P ∈ TTT, ∀ Q, IsMonomialRadiusMove F om V T P Q → Q ∈ TTT ∧ untiltIdealNorm V J₁ Q = untiltIdealNorm V J₁ P) →
        ∀ P ∈ TTT, untiltIdealNorm V J'' P = untiltIdealNorm V J₁ P ^ D

def IsConstOnUnitBall {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (W A : PointSpace Λ K) (J : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) : Prop :=
  ∀ Q, InUnitBall (pullback F.X F.π) W P Q → untiltIdealNorm A J Q = untiltIdealNorm A J P

def ExistsStableBlowupOfNormRatio {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (V : PointSpace Λ K) (T : IdealSheaf Λ K) : Prop :=
  ∀ (J I₀ aa bb : IdealSheaf Λ K) (x' x : ℝ), IsMonomialRadiusStable F om V T V J → IsMonomialRadiusStable F om V T V I₀ →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V bb → x' < x →
    ∃ I, IsMonomialRadiusStable F om V T V I ∧
        ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm F.X F.π P = Real.exp (-1) →
          (untiltIdealNorm V aa P ≤ x * untiltIdealNorm V bb P →
            ∀ R₀ ∈ normalizedBlowup V I₀, IsCenter P R₀ → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R₀ ∧ IsPrincipalAt (pullback V J) R₀) →
          (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ∧
          (untiltIdealNorm V aa P ≤ x' * untiltIdealNorm V bb P → IsConstOnUnitBall F (normalizedBlowup V I₀) V I P ∧ IsConstOnUnitBall F (normalizedBlowup V I) V I₀ P)

def ExistsStableResolvingBlowup {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (V : PointSpace Λ K) (T : IdealSheaf Λ K) : Prop :=
  ∀ J, IsMonomialRadiusStable F om V T V J → ∃ I, IsMonomialRadiusStable F om V T V I ∧
    (∀ R ∈ normalizedBlowup V I, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsConstOnUnitBall F V V J P → IsConstOnUnitBall F V V I P

def WindowPropertiesWithoutLevelIdeals {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop)
    (eqv : PointSpace Λ K → Prop) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ V T r₀, WindowHypotheses (p := p) F eqv V T r₀ → ExistsStableIdealOfBallSup F om stab V T ∧ ExistsStableIdealDominatingPower F om V T ∧ ExistsStableBlowupOfNormRatio F om V T ∧ ExistsStableResolvingBlowup F om V T
end

def WindowPremises (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {m : ℕ}
    (t : Fin m → Λ) {K : Type u} [Field K] [Algebra Λ K] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F₀.X ∧ (∀ N, N? = some N → 1 ≤ N ∧ ∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) ∧
    BoundedSeminormsArePullbacks Vp κ ∧ UntiltFieldIsValued Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def WindowPropositionWithoutLevelIdeals : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    WindowPremises Λ p κ t F₀ N? Vp → BoundaryContainsParameters X'.F t → TubeCoveredByUntiltPoints Vp t X'.F →
    WindowPropertiesWithoutLevelIdeals X'.F (fun P Q : UntiltPoint Vp Λ K' t => IsMove N? X' P Q true)
      (fun V J => IsStableOn Vp t N? X' V V J) (fun V => IsEquivariant Vp t N? X' V)

def TorusWindowPropositionWithoutLevelIdeals : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → TubeCoveredByUntiltPoints Vp t F.toEquivariantBoundaryVariety →
    WindowPropertiesWithoutLevelIdeals F.toEquivariantBoundaryVariety (fun _ _ : UntiltPoint Vp Λ K t => False)
      (fun V J => IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π)) (fun _ => True)
end

export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (levelIdeal IsInvertibleMonomialIdeal)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
