import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs

open scoped NNReal TensorProduct
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P]
abbrev PolydiscSeries (j : ℕ) (P : Type u) := MvPowerSeries (Fin j) P
def HasIntegralCoeffs (f : PolydiscSeries j P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1
def InOpenUnitPolydisc (a : Fin j → P) : Prop := ∀ m, ‖a m‖ < 1
noncomputable def comp (τ : Fin j → PolydiscSeries j P) (f : PolydiscSeries j P) : PolydiscSeries j P :=
  fun J => ∑' I : Fin j →₀ ℕ, coeff I f * coeff J (I.prod fun m e => τ m ^ e)
noncomputable def jacobian (τ : Fin j → PolydiscSeries j P) : PolydiscSeries j P := Matrix.det (Matrix.of fun a b => formalPartialDeriv b (τ a))
def IsPolydiscAutomorphism (τ : Fin j → PolydiscSeries j P) : Prop :=
  (∀ m, HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ < 1) ∧ ‖constantCoeff (jacobian τ)‖ = 1
def HasConstantNorm (f : PolydiscSeries j P) : Prop := constantCoeff f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖
def IsQuotientPolydisc (p : ℕ) (w : Fin j → PolydiscSeries j P) : Prop :=
  (∀ m, HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) ∧ HasConstantNorm (jacobian w) ∧
  (∃ (d : ℕ) (bas : Fin d → PolydiscSeries j P), (∀ i, HasIntegralCoeffs (bas i)) ∧
    (∀ f : PolydiscSeries j P, HasBoundedCoeffs f → ∃ c : Fin d → PolydiscSeries j P, (∀ i, HasBoundedCoeffs (c i)) ∧ f = ∑ i, subst w (c i) * bas i) ∧
    ∀ c : Fin d → PolydiscSeries j P, (∀ i, HasBoundedCoeffs (c i)) → ∀ i, supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i')) ∧
  ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : PolydiscSeries j P, HasIntegralCoeffs f → ∃ g : PolydiscSeries j P, HasIntegralCoeffs g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c
end

structure GaussField (p j : ℕ) (P : Type u) [NormedField P] where
  O : Subalgebra P (PolydiscSeries j P)
  O_eq : ∀ f, f ∈ O ↔ HasBoundedCoeffs f
  E : Type u
  [instNormedField : NormedField E]
  [um : IsUltrametricDist E]
  [cs : CompleteSpace E]
  ψ : O →+* E
  iso : ∀ f : O, ‖ψ f‖ = supNorm (f : PolydiscSeries j P)
  dense : ∀ (x : E) (ε : ℝ), 0 < ε → ∃ a b : O, ‖x - ψ a / ψ b‖ < ε
  u : Fin j → O
  u_eq : ∀ m, (u m : PolydiscSeries j P) = X m
  opb : IsOrthonormalPBasis p fun m => ψ (u m)
  taylor : E →+* PolydiscSeries j E
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_coordinate : ∀ m, taylor (ψ (u m)) = C (ψ (u m)) + X m
  norm_coeff_taylor_le : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
attribute [instance] GaussField.instNormedField GaussField.um GaussField.cs

variable (k : Type u) [Field k] (p : ℕ)

def IsConjugatePair {j : ℕ} {Q : Type u} [NormedField Q] (g : Q ≃+* Q) (τ β β' : Fin j → PolydiscSeries j Q)
    (Δ Δ' : Set (Fin j → PolydiscSeries j Q)) : Prop :=
  (∀ x, ‖g x‖ = ‖x‖) ∧ IsPolydiscAutomorphism τ ∧ (∀ m, comp τ (β' m) = map (g : Q →+* Q) (β m)) ∧
  (∀ δ ∈ Δ, ∃ δ' ∈ Δ', ∀ m, comp τ (δ' m) = comp (fun a => map (g : Q →+* Q) (δ a)) (τ m)) ∧
  ∀ δ' ∈ Δ', ∃ δ ∈ Δ, ∀ m, comp τ (δ' m) = comp (fun a => map (g : Q →+* Q) (δ a)) (τ m)

def IsHomogeneousEverywhere {j : ℕ} {P : Type u} [NormedField P] (β : Fin j → PolydiscSeries j P) (Δ : Set (Fin j → PolydiscSeries j P)) :
    Prop :=
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →+* Q), IsLargeValuedField k Q →
    (∀ x, ‖i x‖ = ‖x‖) → ∀ a : Fin j → Q, InOpenUnitPolydisc a → ∃ g τ, (∀ m, constantCoeff (τ m) = a m) ∧
      IsConjugatePair g τ (fun m => map i (β m)) (fun m => map i (β m))
        ((fun δ m => map i (δ m)) '' Δ) ((fun δ m => map i (δ m)) '' Δ)

structure IsHomogeneousPolydisc {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : GaussField p j P)
    (β : Fin j → G.O) : Prop where
  big : IsLargeValuedField k P
  jc : HasConstantNorm (jacobian fun m => (β m : PolydiscSeries j P))
  all : IsHomogeneousEverywhere k (fun m => (β m : PolydiscSeries j P)) ∅
  gen : ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
    (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → PolydiscSeries j Q), IsLargeValuedField k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧
    (∀ m, constantCoeff (τ m) = 0) ∧
    IsConjugatePair g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β m : PolydiscSeries j P))
      (fun m => map ξ (G.taylor (G.ψ (β m)))) ∅ ∅

section
variable {k p} {j : ℕ} {P : Type u} [NormedField P] (G : GaussField p j P) (β : Fin j → G.O)
  {H : Type u} [NormedField H]
def AgreeOnBase (T₁ T₂ : G.E →+* H) : Prop :=
  (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) ∧
  (∀ c : P, T₁ (G.ψ (algebraMap P G.O c)) = T₂ (G.ψ (algebraMap P G.O c))) ∧
  ∀ m, T₁ (G.ψ (β m)) = T₂ (G.ψ (β m))
def AgreeWithinDistance (d : ℝ) (T₁ T₂ : G.E →+* H) : Prop := AgreeOnBase G β T₁ T₂ ∧ ∀ x, ‖T₂ x - T₁ x‖ ≤ d * ‖x‖
def MatrixDistanceLE {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (T₁ T₂ : G.E →+* H) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ a b, ‖(M.map T₂ * (M.map T₁)⁻¹) a b‖ ≤ c ∧ ‖(M.map T₁ * (M.map T₂)⁻¹) a b‖ ≤ c
def IsSeparableTriangularFrame (k : Type u) [Field k] [Algebra k P] {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E)
    (b : Fin r → G.E) : Prop :=
  (∀ a l, a < l → M a l = 0) ∧ (∀ a, ∃ c : P, c ≠ 0 ∧ M a a = G.ψ (algebraMap P G.O c)) ∧
  ∀ s, ∃ f : Polynomial G.E, f.Monic ∧ (∀ i, f.coeff i ∈ Subfield.closure
      (Set.range (fun c : k => G.ψ (algebraMap P G.O (algebraMap k P c))) ∪
        Set.range fun m => G.ψ (β m))) ∧ f.eval (b s) = 0 ∧ f.Separable
def DistanceLinearBound {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) : Prop :=
  ∃ (a : ℕ) (C₀ t₀ : ℝ), 0 < C₀ ∧ 0 < t₀ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (μ : ℝ),
    AgreeOnBase G β T₁ T₂ → (∀ s, T₁ (b s) = T₂ (b s)) → 0 ≤ μ →
    (∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ^ a ∧ ∀ I, ‖z I‖ ^ p ^ a ≤ Real.exp μ * ‖x‖) →
    ∀ c : ℝ, c < Real.exp t₀ → MatrixDistanceLE G M T₁ T₂ c → MatrixDistanceLE G M T₁ T₂ (Real.exp (C₀ * μ))
def SeparatesPartners {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
    d < 1 → AgreeWithinDistance G β d T₁ T₂ → (∀ s, T₁ (b s) = T₂ (b s)) → MatrixDistanceLE G M T₁ T₂ c → T₁ = T₂
end

def GaussFieldExists : Prop := ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P],
  IsLargeValuedField k P → Nonempty (GaussField p j P)

def LinearlyCompact : Prop := ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P],
  Desingularization.AbsorbingWords.SphericallyComplete P → ∀ (S : ℕ → Set (PolydiscSeries j P)), (∀ n, (S n).Nonempty ∧ S (n + 1) ⊆ S n) →
    (∀ n, ∀ f ∈ S n, HasIntegralCoeffs f) →
    (∀ n, ∀ f ∈ S n, ∀ g ∈ S n, ∀ h ∈ S n, ∀ c : P, ‖c‖ ≤ 1 → f + c • (g - h) ∈ S n) →
    (∀ n (f : PolydiscSeries j P), (∀ T : Finset (Fin j →₀ ℕ), ∃ g ∈ S n, ∀ I ∈ T, coeff I g = coeff I f) → f ∈ S n) →
    (⋂ n, S n).Nonempty

def ForallHomogeneousPolydisc (Y : ∀ {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : GaussField p j P),
    (Fin j → G.O) → Prop) : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : GaussField p j P)
    (β : Fin j → G.O), IsHomogeneousPolydisc k p G β → Y G β

def fiberThroughOrigin {j : ℕ} {P : Type u} [NormedField P] (β : Fin j → PolydiscSeries j P) : Set (Fin j → P) :=
  {a | InOpenUnitPolydisc a ∧ ∀ m, evalTsum a (β m) = constantCoeff (β m)}

def FirstBreakFiniteDeckGroup : Prop := ForallHomogeneousPolydisc k p fun {j P _ _} G β =>
  ∀ a ∈ fiberThroughOrigin (fun m => (β m : PolydiscSeries j P)), a ≠ 0 → ∃ (Δ : Set (Fin j → PolydiscSeries j P)) (ρ : ℝ), ρ ≤ ‖a‖ ∧
    Δ.Finite ∧ (fun m => X m) ∈ Δ ∧ Δ ≠ {fun m => X m} ∧
    (∀ δ, δ ∈ Δ ↔ IsPolydiscAutomorphism δ ∧ (∀ m, supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, comp δ (β m : PolydiscSeries j P) = β m) ∧
    (∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m) ∧
    IsHomogeneousEverywhere k (fun m => (β m : PolydiscSeries j P)) Δ

def SeparationExtendsBeyondOne : Prop := ForallHomogeneousPolydisc k p fun {_ _ _ _} G β =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E), IsSeparableTriangularFrame G β k M b →
    DistanceLinearBound G β M b → SeparatesPartners G β M b 1 → ∃ c : ℝ, 1 < c ∧ SeparatesPartners G β M b c

def FiberFiniteOfSeparated : Prop := ForallHomogeneousPolydisc k p fun {j P _ _} G β =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ), IsSeparableTriangularFrame G β k M b →
    DistanceLinearBound G β M b → 1 < c → SeparatesPartners G β M b c → (fiberThroughOrigin fun m => (β m : PolydiscSeries j P)).Finite

end Desingularization.NonarchimedeanAnalysis.Polydisc
