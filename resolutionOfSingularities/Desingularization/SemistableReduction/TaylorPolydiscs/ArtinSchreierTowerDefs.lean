import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

section
variable (p : ℕ) {j : ℕ} {P : Type u} [NormedField P]

noncomputable def artinSchreierSubst (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => if m = a then X m ^ p - C (π ^ (p - 1)) * X m else X m

def IsAutFixingOrigin (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism v ∧ ∀ m, constantCoeff (v m) = 0

inductive IsArtinSchreierTower : ℕ → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Prop
  | base (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IsAutFixingOrigin v → IsArtinSchreierTower 0 v
  | step (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P) (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IsArtinSchreierTower r w → π ≠ 0 → ‖π‖ < 1 → IsAutFixingOrigin v →
      IsArtinSchreierTower (r + 1) fun m => (subst w (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

def InvariantsGeneratedBy (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ((∀ δ ∈ Δ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔ ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = subst w g)

structure IsFreeAutGroup (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ρ : ℝ) : Prop where
  fin : Δ.Finite
  one : (fun m => X m) ∈ Δ
  aut : ∀ δ ∈ Δ, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ
  mul : ∀ δ ∈ Δ, ∀ δ' ∈ Δ, (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m)) ∈ Δ
  free : ∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m
end

variable (k : Type u) [Field k] (p : ℕ)

def TowerProperties : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p], IsMaximalValuedField P →
  ∀ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsArtinSchreierTower p r w →
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w ∧ (∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst w g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm g) ∧
    (∀ (r' : ℕ) (w' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsArtinSchreierTower p r' w' → IsArtinSchreierTower p (r + r') fun m => (subst w (w' m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), IsIsometric i →
      IsArtinSchreierTower p r (fun m => map i (w m)) ∧
      (∀ z : Fin j → Q, {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (w m)) = z m}.encard ≤ (p ^ r : ℕ)) ∧
      (IsAlgClosed Q → ∀ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z →
        {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (w m)) = z m}.encard = (p ^ r : ℕ))

def OrderPAutIsTranslation : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p], IsMaximalValuedField P →
  ∀ (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a₀ : Fin j), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ → constantCoeff (τ a₀) ≠ 0 →
    (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖) → (∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) →
    ∃ (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P), IsAutFixingOrigin v ∧ ‖π‖ = ‖constantCoeff (τ a₀)‖ ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (v m) = v m + if m = a then C π else 0) ∧
      InvariantsGeneratedBy {τ} fun m => (subst v (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

def ConstantDisplacementOnQuotient : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  ∀ (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Δ Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ρ : ℝ) (r : ℕ) (w σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), ρ < 1 →
    IsFreeAutGroup Δ ρ → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ → Γ ⊆ Δ → IsFreeAutGroup Γ ρ → IsArtinSchreierTower p r w → InvariantsGeneratedBy Γ w → σ ∈ Δ → σ ∉ Γ →
    (∀ γ ∈ Γ, ∃ γ' ∈ Γ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (σ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (γ' m)) →
    ∃ (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a₀ : Fin j), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = subst w (τ m)) ∧
      constantCoeff (τ a₀) ≠ 0 ∧ ‖constantCoeff (τ a₀)‖ ≤ ρ ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖

def ExistsTowerQuotient : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  ∀ (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ρ : ℝ), ρ < 1 → IsFreeAutGroup Δ ρ → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ →
    ∃ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsArtinSchreierTower p r w ∧ Δ.encard = (p ^ r : ℕ) ∧ InvariantsGeneratedBy Δ w ∧
      (r ≠ 0 → ‖jacobianAtOrigin w‖ ≤ ρ ^ (p - 1))

def InvariantsBaseChange : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CharP P p], IsMaximalValuedField P →
  ∀ (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ρ : ℝ) (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), ρ < 1 → IsFreeAutGroup Δ ρ →
    IsArtinSchreierTower p r w → Δ.encard = (p ^ r : ℕ) → InvariantsGeneratedBy Δ w →
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q), IsMaximalValuedField Q → IsIsometric i →
      InvariantsGeneratedBy ((fun δ m => map i (δ m)) '' Δ) (fun m => map i (w m)) ∧
      ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
        ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (w m))) ↔
          ∃ δ ∈ Δ, ∀ m, a' m = Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (δ m)))

def GenericConjugateOrigin {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (Δ : Set (Fin j → G.O)) : Prop :=
  ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
    (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ IsIsometric ξ ∧
    (∀ m, constantCoeff (τ m) = 0) ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      (fun m => map ξ (G.taylor (G.ψ (β m))))
      ((fun δ m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ)
      ((fun δ m => map ξ (G.taylor (G.ψ (δ m))) - C (ξ (G.ψ (G.u m)))) '' Δ)

def IsTowerFieldMap {p j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (w : Fin j → G.O) (σ : G.E →+* G.E) : Prop :=
  IsIsometric σ ∧ (∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
    σ (G.ψ f) = G.ψ f') ∧
  ∀ x, G.taylor (σ x) = subst (fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) (map σ (G.taylor x))

def ExistsTowerFieldMap : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  ∀ (r : ℕ) (w : Fin j → G.O), IsArtinSchreierTower p r (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) →
    IsArtinSchreierTower p r (fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) ∧
    ∃ σ, IsTowerFieldMap G w σ ∧ Module.finrank σ.fieldRange G.E = p ^ r

def QuotientHomogeneous : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {j P _ _} G β =>
  ∀ (Δ : Set (Fin j → G.O)) (ρ : ℝ) (r : ℕ) (w β' : Fin j → G.O), ρ < 1 →
    let Δ' : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (fun δ m => (δ m : _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' Δ
    IsFreeAutGroup Δ' ρ → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) Δ' → GenericConjugateOrigin k p G β Δ →
    IsArtinSchreierTower p r (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) → Δ'.encard = (p ^ r : ℕ) → InvariantsGeneratedBy Δ' (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) →
    (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun a => (w a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β'

def FiberThroughOriginOverExtensions : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {j P _ _} G β =>
  (∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), IsIsometric i →
    Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = (fun a m => i (a m)) '' Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
  (∀ ρ : ℝ, ρ < 1 → {a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) | ‖a‖ ≤ ρ}.Finite) ∧
  (∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
    d < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂ → T₁ ≠ T₂ → ∃ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), a ≠ 0 ∧ ‖a‖ ≤ d) ∧
  ∀ (ρ : ℝ) (Δ : Set (Fin j → G.O)), ρ < 1 →
    (∀ δ : Fin j → G.O, δ ∈ Δ ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => (δ a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = β m) → GenericConjugateOrigin k p G β Δ

def ExistsTowerFactorization : Prop := Desingularization.NonarchimedeanAnalysis.Polydisc.ForallHomogeneousPolydisc k p fun {j P _ _} G β => (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite →
  ∃ (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (β' : Fin j → G.O), IsArtinSchreierTower p r w ∧
    (∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β' ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q), IsIsometric i →
      ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) → a = a'

end Desingularization.SemistableReduction.UniversalPolydiscs
