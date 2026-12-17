import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.VisibleFlows
import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

structure ArtinSchreierTower (j : ℕ) (P : Type u) [NormedField P] where
  r : ℕ
  v : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  a : ℕ → Fin j
  π : ℕ → P
  aut : ∀ i, IsAutFixingOrigin (v i)
  π_lt : ∀ i, π i ≠ 0 ∧ ‖π i‖ < 1

noncomputable def ArtinSchreierTower.levelCoords (p : ℕ) {j : ℕ} {P : Type u} [NormedField P] (T : ArtinSchreierTower j P) : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P
  | 0 => T.v 0
  | i + 1 => fun m => (subst (T.levelCoords p i) (subst (artinSchreierSubst p (T.a i) (T.π i) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T.v (i + 1) m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

variable (k : Type u) [Field k] (p : ℕ)

def ArtinSchreierTower.PreservesLevels {j : ℕ} {P : Type u} [NormedField P] (T : ArtinSchreierTower j P) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (g : P ≃+* P)
    (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  IsIsometric g ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m) = map (g : P →+* P) (β m)) ∧ ∀ i ≤ T.r, ∃ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (T.levelCoords p i m) = subst (fun l => map (g : P →+* P) (T.levelCoords p i l)) (τ' m)

def ArtinSchreierTower.HasFiniteOrbits {j : ℕ} {P : Type u} [NormedField P] (T : ArtinSchreierTower j P) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ L : Set (Fin j → P), (∀ a ∈ L, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) → ∃ S : Set (Fin j → P), S.Finite ∧ S ⊆ L ∧ ∀ a ∈ L, ∃ a₀ ∈ S,
    ∃ g τ, T.PreservesLevels p β g τ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m

def DescendsOfConstantOnFibers : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
    (∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) → Desingularization.NonarchimedeanAnalysis.evalTsum a f = Desingularization.NonarchimedeanAnalysis.evalTsum a' f) →
    ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm g = Desingularization.NonarchimedeanAnalysis.supNorm f ∧ f = subst w g

def HomogeneousOfFlatQuotientCoordinates : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t →
    ∀ w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsQuotientCoordinates S hj .flat w β' → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β' ∅

def IsUniversalLeafDisc {j : ℕ} {P : Type u} [NormedField P] (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (U u : Fin j → PowerSeries P)
    (A : PowerSeries P) : Prop :=
  (∀ m, CoeffNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0) ∧ CoeffNormLeOne A ∧ PowerSeries.constantCoeff A = 0 ∧
  (∃ n, ‖PowerSeries.coeff n A‖ = 1) ∧ PowerSeries.coeff 1 A ≠ 0 ∧
  (∀ m, (subst u (w m) : PowerSeries P) = PowerSeries.subst A (U m)) ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q), IsIsometric i → ∀ (σ : Type) [Fintype σ]
    (a : Fin j → MvPowerSeries σ Q) (f : MvPowerSeries σ Q), (∀ m, CoeffNormLeOne (a m) ∧ constantCoeff (a m) = 0) →
    CoeffNormLeOne f → constantCoeff f = 0 →
    (∀ m, (subst a (map i (w m)) : MvPowerSeries σ Q) = PowerSeries.subst f (PowerSeries.map i (U m))) →
    ∃ θ : MvPowerSeries σ Q, CoeffNormLeOne θ ∧ constantCoeff θ = 0 ∧ PowerSeries.subst θ (PowerSeries.map i A) = f ∧
      ∀ m, a m = PowerSeries.subst θ (PowerSeries.map i (u m))

def ExistsUniversalLeafDisc : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (T : ArtinSchreierTower j P)
    (β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) (lam : P) (U : Fin j → PowerSeries P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → lam ≠ 0 →
    (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst (T.levelCoords p T.r) (β' m)) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) → T.HasFiniteOrbits p β →
    (∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a') →
    (∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) →
    (∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) →
    ∃ u A, IsUniversalLeafDisc (T.levelCoords p T.r) U u A

end Desingularization.LogResolution.ArtinSchreierFlows
