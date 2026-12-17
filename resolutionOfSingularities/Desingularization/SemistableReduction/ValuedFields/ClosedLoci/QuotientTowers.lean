import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable (p : ℕ) {j : ℕ} {P : Type u} [NormedField P]

noncomputable def artinSchreier (a : Fin j) (π : P) : Fin j → series j P :=
  fun m => if m = a then X m ^ p - C (π ^ (p - 1)) * X m else X m

def autIdentityComponent (v : Fin j → series j P) : Prop := IsAutomorphism v ∧ ∀ m, constantCoeff (v m) = 0

inductive IsTower : ℕ → (Fin j → series j P) → Prop
  | base (v : Fin j → series j P) : autIdentityComponent v → IsTower 0 v
  | step (r : ℕ) (w : Fin j → series j P) (a : Fin j) (π : P) (v : Fin j → series j P) : IsTower r w → π ≠ 0 → ‖π‖ < 1 → autIdentityComponent v →
      IsTower (r + 1) fun m => (subst w (subst (artinSchreier p a π : Fin j → series j P) (v m) : series j P) : series j P)

def IsInvariantUnder (Δ : Set (Fin j → series j P)) (w : Fin j → series j P) : Prop :=
  ∀ f : series j P, IsBounded f → ((∀ δ ∈ Δ, comparison δ f = f) ↔ ∃ g : series j P, IsBounded g ∧ f = subst w g)

structure FreeFiniteAction (Δ : Set (Fin j → series j P)) (ρ : ℝ) : Prop where
  fin : Δ.Finite
  one : (fun m => X m) ∈ Δ
  aut : ∀ δ ∈ Δ, IsAutomorphism δ ∧ ∀ m, supNorm (δ m - X m) ≤ ρ
  mul : ∀ δ ∈ Δ, ∀ δ' ∈ Δ, (fun m => comparison δ (δ' m)) ∈ Δ
  free : ∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m
end

variable (k : Type u) [Field k] (p : ℕ)

def towerOfExtensions : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p], IsMaximallyComplete P →
  ∀ (r : ℕ) (w : Fin j → series j P), IsTower p r w →
    IsQuotient p w ∧ (∀ g : series j P, IsBounded g → IsBounded (subst w g : series j P) ∧ supNorm (subst w g : series j P) = supNorm g) ∧
    (∀ (r' : ℕ) (w' : Fin j → series j P), IsTower p r' w' → IsTower p (r + r') fun m => (subst w (w' m) : series j P)) ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), iso i →
      IsTower p r (fun m => map i (w m)) ∧
      (∀ z : Fin j → Q, {a | IsInDomain a ∧ ∀ m, evalAt a (map i (w m)) = z m}.encard ≤ (p ^ r : ℕ)) ∧
      (IsAlgClosed Q → ∀ z : Fin j → Q, IsInDomain z →
        {a | IsInDomain a ∧ ∀ m, evalAt a (map i (w m)) = z m}.encard = (p ^ r : ℕ))

def cyclicLayer : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p], IsMaximallyComplete P →
  ∀ (τ : Fin j → series j P) (a₀ : Fin j), IsAutomorphism τ → constantCoeff (τ a₀) ≠ 0 →
    (∀ m, supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖) → (∀ m, (comparison τ)^[p] (X m) = X m) →
    ∃ (v : Fin j → series j P) (a : Fin j) (π : P), autIdentityComponent v ∧ ‖π‖ = ‖constantCoeff (τ a₀)‖ ∧
      (∀ m, comparison τ (v m) = v m + if m = a then C π else 0) ∧
      IsInvariantUnder {τ} fun m => (subst v (artinSchreier p a π m : series j P) : series j P)

def constantDisplacement : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
  ∀ (β : Fin j → series j P) (Δ Γ : Set (Fin j → series j P)) (ρ : ℝ) (r : ℕ) (w σ : Fin j → series j P), ρ < 1 →
    FreeFiniteAction Δ ρ → AllHomsAgree k β Δ → Γ ⊆ Δ → FreeFiniteAction Γ ρ → IsTower p r w → IsInvariantUnder Γ w → σ ∈ Δ → σ ∉ Γ →
    (∀ γ ∈ Γ, ∃ γ' ∈ Γ, ∀ m, comparison γ (σ m) = comparison σ (γ' m)) →
    ∃ (τ : Fin j → series j P) (a₀ : Fin j), IsAutomorphism τ ∧ (∀ m, comparison σ (w m) = subst w (τ m)) ∧
      constantCoeff (τ a₀) ≠ 0 ∧ ‖constantCoeff (τ a₀)‖ ≤ ρ ∧
      ∀ m, supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖

def quotientTower : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
  ∀ (β : Fin j → series j P) (Δ : Set (Fin j → series j P)) (ρ : ℝ), ρ < 1 → FreeFiniteAction Δ ρ → AllHomsAgree k β Δ →
    ∃ (r : ℕ) (w : Fin j → series j P), IsTower p r w ∧ Δ.encard = (p ^ r : ℕ) ∧ IsInvariantUnder Δ w ∧
      (r ≠ 0 → ‖linearPart w‖ ≤ ρ ^ (p - 1))

def invariantBaseChange : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p], IsMaximallyComplete P →
  ∀ (Δ : Set (Fin j → series j P)) (ρ : ℝ) (r : ℕ) (w : Fin j → series j P), ρ < 1 → FreeFiniteAction Δ ρ →
    IsTower p r w → Δ.encard = (p ^ r : ℕ) → IsInvariantUnder Δ w →
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q), IsMaximallyComplete Q → iso i →
      IsInvariantUnder ((fun δ m => map i (δ m)) '' Δ) (fun m => map i (w m)) ∧
      ∀ a a' : Fin j → Q, IsInDomain a → IsInDomain a' →
        ((∀ m, evalAt a (map i (w m)) = evalAt a' (map i (w m))) ↔
          ∃ δ ∈ Δ, ∀ m, a' m = evalAt a (map i (δ m)))

def genericDivisor {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : GlobalFrame p j P) (β : Fin j → G.O)
    (Δ : Set (Fin j → G.O)) : Prop :=
  ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
    (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → series j Q), LargeAction k Q ∧ iso ξ ∧
    (∀ m, constantCoeff (τ m) = 0) ∧
    IsConjugate g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β m : series j P))
      (fun m => map ξ (G.taylor (G.ψ (β m))))
      ((fun δ m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ)
      ((fun δ m => map ξ (G.taylor (G.ψ (δ m))) - C (ξ (G.ψ (G.u m)))) '' Δ)

def IsSigmaStable {p j : ℕ} {P : Type u} [NormedField P] (G : GlobalFrame p j P) (w : Fin j → G.O) (σ : G.E →+* G.E) : Prop :=
  iso σ ∧ (∀ f f' : G.O, (f' : series j P) = subst (fun m => (w m : series j P)) (f : series j P) →
    σ (G.ψ f) = G.ψ f') ∧
  ∀ x, G.taylor (σ x) = subst (fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) (map σ (G.taylor x))

def sigmaExtension : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : GlobalFrame p j P), LargeAction k P →
  ∀ (r : ℕ) (w : Fin j → G.O), IsTower p r (fun m => (w m : series j P)) →
    IsTower p r (fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) ∧
    ∃ σ, IsSigmaStable G w σ ∧ Module.finrank σ.fieldRange G.E = p ^ r

def quotientPropertyDatum : Prop := HasPropertyEverywhere k p fun {j P _ _} G β =>
  ∀ (Δ : Set (Fin j → G.O)) (ρ : ℝ) (r : ℕ) (w β' : Fin j → G.O), ρ < 1 →
    let Δ' : Set (Fin j → series j P) := (fun δ m => (δ m : _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.series j P)) '' Δ
    FreeFiniteAction Δ' ρ → AllHomsAgree k (fun m => (β m : series j P)) Δ' → genericDivisor k p G β Δ →
    IsTower p r (fun m => (w m : series j P)) → Δ'.encard = (p ^ r : ℕ) → IsInvariantUnder Δ' (fun m => (w m : series j P)) →
    (∀ m, (β m : series j P) = subst (fun a => (w a : series j P)) (β' m : series j P)) → PropertyDatum k p G β'

def fiberExtension : Prop := HasPropertyEverywhere k p fun {j P _ _} G β =>
  (∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), iso i →
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber (fun m => map i (β m : series j P)) = (fun a m => i (a m)) '' Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)) ∧
  (∀ ρ : ℝ, ρ < 1 → {a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P) | ‖a‖ ≤ ρ}.Finite) ∧
  (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
    d < 1 → partner G β d T₁ T₂ → T₁ ≠ T₂ → ∃ a ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P), a ≠ 0 ∧ ‖a‖ ≤ d) ∧
  ∀ (ρ : ℝ) (Δ : Set (Fin j → G.O)), ρ < 1 →
    (∀ δ : Fin j → G.O, δ ∈ Δ ↔ IsAutomorphism (fun m => (δ m : series j P)) ∧ (∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) ∧
      ∀ m, comparison (fun a => (δ a : series j P)) (β m : series j P) = β m) → genericDivisor k p G β Δ

def flatTensor : Prop := HasPropertyEverywhere k p fun {j P _ _} G β => (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.fiber fun m => (β m : series j P)).Finite →
  ∃ (r : ℕ) (w : Fin j → series j P) (β' : Fin j → G.O), IsTower p r w ∧
    (∀ m, (β m : series j P) = subst w (β' m : series j P)) ∧ PropertyDatum k p G β' ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), iso i →
      ∀ a a' : Fin j → Q, IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map i (β' m : series j P)) = evalAt a' (map i (β' m : series j P))) → a = a'

end Desingularization.SemistableReduction.RegularModels.HullDynamics
