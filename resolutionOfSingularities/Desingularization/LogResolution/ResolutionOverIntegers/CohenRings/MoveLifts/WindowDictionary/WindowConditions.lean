import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

def SupremumWindowHypotheses {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K)
    (T : IdealSheaf Λ K) : Prop :=
  (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q, IsMonomialRadiusMove F om V T P Q → Q ∈ boundaryPoints (Vp := Vp) (t := t) F V) ∧
  (∀ I, stab V I → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V,
    (∀ Q, om P Q → ballSupNorm F V T I Q = ballSupNorm F V T I P) ∧
    (∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
      ballSupNorm F V T I Q = ballSupNorm F V T I P)) ∧
  (∀ I, stab V I → ∃ (D : ℕ) (J : IdealSheaf Λ K), 1 ≤ D ∧ IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, untiltIdealNorm V J P = ballSupNorm F V T I P ^ D)

def IsBoundaryNonemptyConnected {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) : Prop :=
  (∃ R ∈ V, (1 : K) ∉ pullback F.X F.π R) ∧
  ∀ A B : Set (Subalgebra Λ K),
    (∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R → (R ∈ A ∨ R ∈ B)) → Disjoint A B →
    (∀ R ∈ A, ∀ R' ∈ V, (1 : K) ∉ pullback F.X F.π R' → R' ≤ R → R' ∈ A) →
    (∀ R ∈ B, ∀ R' ∈ V, (1 : K) ∉ pullback F.X F.π R' → R' ≤ R → R' ∈ B) →
    (A ∩ {R | R ∈ V ∧ (1 : K) ∉ pullback F.X F.π R} = ∅ ∨ B ∩ {R | R ∈ V ∧ (1 : K) ∉ pullback F.X F.π R} = ∅)

def WindowConditions {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K)
    (T : IdealSheaf Λ K) : Prop :=
  ExistsStableIdealOfBallSup F om stab V T ∧ ExistsStableIdealDominatingPower F om V T ∧ ExistsStableBlowupOfNormRatio F om V T ∧ ExistsStableResolvingBlowup F om V T
end
section
variable (Λ : Type u) [CommRing Λ]

def SupremumWindowOfHypotheses : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
  [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
  (om : UntiltPointRel Vp Λ K t) (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K),
  SupremumWindowHypotheses F om stab V T → ExistsStableIdealOfBallSup F om stab V T

def HomogeneousNormConstAlongOpenMoves : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
    (F₀ : EquivariantBoundaryVariety Λ K 0) (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) (V : PointSpace Λ K') (T : IdealSheaf Λ K') (r₀ : ℕ),
    WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t none X' V) V T r₀ →
    ∀ J, IsCoherentIdeal V J → X'.F.G.IsHomogeneousIdeal V J → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) X'.F V, ∀ Q, IsMove none X' P Q true →
      untiltIdealNorm V J Q = untiltIdealNorm V J P

def WindowConditionsOfNoMoves : Prop :=
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
    (F₀ : EquivariantBoundaryVariety Λ K 0) (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) (V : PointSpace Λ K') (T : IdealSheaf Λ K') (r₀ : ℕ),
    WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t none X' V) V T r₀ →
    (∀ J, IsCoherentIdeal V J → X'.F.G.IsHomogeneousIdeal V J → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) X'.F V, ∀ Q, IsMove none X' P Q true →
      untiltIdealNorm V J Q = untiltIdealNorm V J P) →
    WindowConditions X'.F (fun _ _ : UntiltPoint Vp Λ K' t => False)
      (fun V J => IsCoherentIdeal V J ∧ X'.F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback X'.F.X X'.F.π)) V T →
    WindowConditions X'.F (fun P Q : UntiltPoint Vp Λ K' t => IsMove none X' P Q true) (fun V J => IsStableOn Vp t none X' V V J) V T
end
section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def WindowConditionsOfConnectedBoundaryOverBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) (l : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    WindowPremises Λ p κ t F₀ N? Vp → BoundaryContainsParameters X'.F t → TubeCoveredByUntiltPoints Vp t X'.F → MonicPolynomialsHaveRoots Vp →
    (∀ V T r₀, WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t N? X' V) V T r₀ → IsBoundaryNonemptyConnected X'.F V →
      WindowConditions X'.F (fun P Q : UntiltPoint Vp Λ K' t => IsMove N? X' P Q true) (fun V J => IsStableOn Vp t N? X' V V J) V T) →
    ∀ V T r₀, WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t N? X' V) V T r₀ →
      WindowConditions X'.F (fun P Q : UntiltPoint Vp Λ K' t => IsMove N? X' P Q true) (fun V J => IsStableOn Vp t N? X' V V J) V T

def WindowConditionsOfConnectedBoundaryTorus : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : InvertibleBoundaryVariety Λ K j p t)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp → TubeCoveredByUntiltPoints Vp t F.toEquivariantBoundaryVariety → MonicPolynomialsHaveRoots Vp →
    (∀ V T r₀, WindowHypotheses (p := p) F.toEquivariantBoundaryVariety (fun _ => True) V T r₀ → IsBoundaryNonemptyConnected F.toEquivariantBoundaryVariety V →
      WindowConditions F.toEquivariantBoundaryVariety (fun _ _ : UntiltPoint Vp Λ K t => False) (fun V J => IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π)) V T) →
    ∀ V T r₀, WindowHypotheses (p := p) F.toEquivariantBoundaryVariety (fun _ => True) V T r₀ →
      WindowConditions F.toEquivariantBoundaryVariety (fun _ _ : UntiltPoint Vp Λ K t => False) (fun V J => IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π)) V T
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
