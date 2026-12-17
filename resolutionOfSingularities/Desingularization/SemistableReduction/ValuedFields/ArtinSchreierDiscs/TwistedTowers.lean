import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

structure Twist (j : ℕ) (P : Type u) [NormedField P] where
  r : ℕ
  v : ℕ → Fin j → series j P
  a : ℕ → Fin j
  π : ℕ → P
  aut : ∀ i, autIdentityComponent (v i)
  π_lt : ∀ i, π i ≠ 0 ∧ ‖π i‖ < 1

noncomputable def Twist.invariantDomain (p : ℕ) {j : ℕ} {P : Type u} [NormedField P] (T : Twist j P) : ℕ → Fin j → series j P
  | 0 => T.v 0
  | i + 1 => fun m => (subst (T.invariantDomain p i) (subst (artinSchreier p (T.a i) (T.π i) : Fin j → series j P) (T.v (i + 1) m) : series j P) : series j P)

variable (k : Type u) [Field k] (p : ℕ)

def Twist.IsInvariant {j : ℕ} {P : Type u} [NormedField P] (T : Twist j P) (β : Fin j → series j P) (g : P ≃+* P)
    (τ : Fin j → series j P) : Prop :=
  iso g ∧ IsAutomorphism τ ∧ (∀ m, comparison τ (β m) = map (g : P →+* P) (β m)) ∧ ∀ i ≤ T.r, ∃ τ' : Fin j → series j P,
    IsAutomorphism τ' ∧ ∀ m, comparison τ (T.invariantDomain p i m) = subst (fun l => map (g : P →+* P) (T.invariantDomain p i l)) (τ' m)

def Twist.HasFiniteOrbits {j : ℕ} {P : Type u} [NormedField P] (T : Twist j P) (β : Fin j → series j P) : Prop :=
  ∀ L : Set (Fin j → P), (∀ a ∈ L, IsInDomain a) → ∃ S : Set (Fin j → P), S.Finite ∧ S ⊆ L ∧ ∀ a ∈ L, ∃ a₀ ∈ S,
    ∃ g τ, T.IsInvariant p β g τ ∧ ∀ m, evalAt (fun l => g (a₀ l)) (τ m) = a m

def HasConstantFibers : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (w : Fin j → series j P)
    (f : series j P), LargeAction k P → IsQuotient p w → IsBounded f →
    (∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (w m) = evalAt a' (w m)) → evalAt a f = evalAt a' f) →
    ∃ g : series j P, IsBounded g ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f ∧ f = subst w g

def IsFlatMorphism : Prop := IsTrueAtAllIsometricEmbeddings k fun {K P _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : ChartPredatum p η t j), LargeAction k P → IsSeparatingBasis k t →
    ∀ w β' : Fin j → series j P, IsTowerLevel S hj .flat w β' → AllHomsAgree k β' ∅

def IsLeaf {j : ℕ} {P : Type u} [NormedField P] (w : Fin j → series j P) (U u : Fin j → PowerSeries P)
    (A : PowerSeries P) : Prop :=
  (∀ m, IntegralityCondition (u m) ∧ PowerSeries.constantCoeff (u m) = 0) ∧ IntegralityCondition A ∧ PowerSeries.constantCoeff A = 0 ∧
  (∃ n, ‖PowerSeries.coeff n A‖ = 1) ∧ PowerSeries.coeff 1 A ≠ 0 ∧
  (∀ m, (subst u (w m) : PowerSeries P) = PowerSeries.subst A (U m)) ∧
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q), iso i → ∀ (σ : Type) [Fintype σ]
    (a : Fin j → MvPowerSeries σ Q) (f : MvPowerSeries σ Q), (∀ m, IntegralityCondition (a m) ∧ constantCoeff (a m) = 0) →
    IntegralityCondition f → constantCoeff f = 0 →
    (∀ m, (subst a (map i (w m)) : MvPowerSeries σ Q) = PowerSeries.subst f (PowerSeries.map i (U m))) →
    ∃ θ : MvPowerSeries σ Q, IntegralityCondition θ ∧ constantCoeff θ = 0 ∧ PowerSeries.subst θ (PowerSeries.map i A) = f ∧
      ∀ m, a m = PowerSeries.subst θ (PowerSeries.map i (u m))

def ExistsLeaf : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (T : Twist j P)
    (β β' : Fin j → series j P) (i : Fin j) (lam : P) (U : Fin j → PowerSeries P), LargeAction k P → lam ≠ 0 →
    (∀ m, IsBounded (β' m) ∧ β m = subst (T.invariantDomain p T.r) (β' m)) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β) → T.HasFiniteOrbits p β →
    (∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (β' m) = evalAt a' (β' m)) → a = a') →
    (∀ m, IntegralityCondition (U m) ∧ PowerSeries.constantCoeff (U m) = 0) →
    (∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) →
    ∃ u A, IsLeaf (T.invariantDomain p T.r) U u A

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
