import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
open scoped NNReal TensorProduct
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {P : Type u} [NormedField P]
abbrev series (j : ℕ) (P : Type u) := MvPowerSeries (Fin j) P
def IsIntegral (f : series j P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1
def IsInDomain (a : Fin j → P) : Prop := ∀ m, ‖a m‖ < 1
noncomputable def comparison (τ : Fin j → series j P) (f : series j P) : series j P :=
  fun J => ∑' I : Fin j →₀ ℕ, coeff I f * coeff J (I.prod fun m e => τ m ^ e)
noncomputable def jacobian (τ : Fin j → series j P) : series j P := Matrix.det (Matrix.of fun a b => pairing b (τ a))
def IsAutomorphism (τ : Fin j → series j P) : Prop :=
  (∀ m, IsIntegral (τ m) ∧ ‖constantCoeff (τ m)‖ < 1) ∧ ‖constantCoeff (jacobian τ)‖ = 1
def IsLocallyConstant (f : series j P) : Prop := constantCoeff f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖
def IsQuotient (p : ℕ) (w : Fin j → series j P) : Prop :=
  (∀ m, IsIntegral (w m) ∧ constantCoeff (w m) = 0) ∧ IsLocallyConstant (jacobian w) ∧
  (∃ (d : ℕ) (bas : Fin d → series j P), (∀ i, IsIntegral (bas i)) ∧
    (∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧ f = ∑ i, subst w (c i) * bas i) ∧
    ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i, supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i')) ∧
  ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : series j P, IsIntegral f → ∃ g : series j P, IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c
end

structure GlobalFrame (p j : ℕ) (P : Type u) [NormedField P] where
  O : Subalgebra P (series j P)
  O_eq : ∀ f, f ∈ O ↔ IsBounded f
  E : Type u
  [instNormalForm : NormedField E]
  [um : IsUltrametricDist E]
  [cs : CompleteSpace E]
  ψ : O →+* E
  iso : ∀ f : O, ‖ψ f‖ = supNorm (f : series j P)
  dense : ∀ (x : E) (ε : ℝ), 0 < ε → ∃ a b : O, ‖x - ψ a / ψ b‖ < ε
  u : Fin j → O
  u_eq : ∀ m, (u m : series j P) = X m
  opb : IsOrthogonalBasis p fun m => ψ (u m)
  taylor : E →+* series j E
  taylor_coeff : ∀ x, constantCoeff (taylor x) = x
  taylor_unit : ∀ m, taylor (ψ (u m)) = C (ψ (u m)) + X m
  taylor_le : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
attribute [instance] GlobalFrame.instNormalForm GlobalFrame.um GlobalFrame.cs

variable (k : Type u) [Field k] (p : ℕ)

def IsConjugate {j : ℕ} {Q : Type u} [NormedField Q] (g : Q ≃+* Q) (τ β β' : Fin j → series j Q)
    (Δ Δ' : Set (Fin j → series j Q)) : Prop :=
  (∀ x, ‖g x‖ = ‖x‖) ∧ IsAutomorphism τ ∧ (∀ m, comparison τ (β' m) = map (g : Q →+* Q) (β m)) ∧
  (∀ δ ∈ Δ, ∃ δ' ∈ Δ', ∀ m, comparison τ (δ' m) = comparison (fun a => map (g : Q →+* Q) (δ a)) (τ m)) ∧
  ∀ δ' ∈ Δ', ∃ δ ∈ Δ, ∀ m, comparison τ (δ' m) = comparison (fun a => map (g : Q →+* Q) (δ a)) (τ m)

def AllHomsAgree {j : ℕ} {P : Type u} [NormedField P] (β : Fin j → series j P) (Δ : Set (Fin j → series j P)) :
    Prop :=
  ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →+* Q), LargeAction k Q →
    (∀ x, ‖i x‖ = ‖x‖) → ∀ a : Fin j → Q, IsInDomain a → ∃ g τ, (∀ m, constantCoeff (τ m) = a m) ∧
      IsConjugate g τ (fun m => map i (β m)) (fun m => map i (β m))
        ((fun δ m => map i (δ m)) '' Δ) ((fun δ m => map i (δ m)) '' Δ)

structure PropertyDatum {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : GlobalFrame p j P)
    (β : Fin j → G.O) : Prop where
  big : LargeAction k P
  jc : IsLocallyConstant (jacobian fun m => (β m : series j P))
  all : AllHomsAgree k (fun m => (β m : series j P)) ∅
  gen : ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q)
    (ξ : G.E →+* Q) (g : Q ≃+* Q) (τ : Fin j → series j Q), LargeAction k Q ∧ (∀ x, ‖ξ x‖ = ‖x‖) ∧
    (∀ m, constantCoeff (τ m) = 0) ∧
    IsConjugate g τ (fun m => map ((ξ.comp G.ψ).comp (algebraMap P G.O)) (β m : series j P))
      (fun m => map ξ (G.taylor (G.ψ (β m)))) ∅ ∅

section
variable {k p} {j : ℕ} {P : Type u} [NormedField P] (G : GlobalFrame p j P) (β : Fin j → G.O)
  {H : Type u} [NormedField H]
def AgreeOn (T₁ T₂ : G.E →+* H) : Prop :=
  (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) ∧
  (∀ c : P, T₁ (G.ψ (algebraMap P G.O c)) = T₂ (G.ψ (algebraMap P G.O c))) ∧
  ∀ m, T₁ (G.ψ (β m)) = T₂ (G.ψ (β m))
def partner (d : ℝ) (T₁ T₂ : G.E →+* H) : Prop := AgreeOn G β T₁ T₂ ∧ ∀ x, ‖T₂ x - T₁ x‖ ≤ d * ‖x‖
def LengthLe {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (T₁ T₂ : G.E →+* H) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ a b, ‖(M.map T₂ * (M.map T₁)⁻¹) a b‖ ≤ c ∧ ‖(M.map T₁ * (M.map T₂)⁻¹) a b‖ ≤ c
def IsFramed (k : Type u) [Field k] [Algebra k P] {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E)
    (b : Fin r → G.E) : Prop :=
  (∀ a l, a < l → M a l = 0) ∧ (∀ a, ∃ c : P, c ≠ 0 ∧ M a a = G.ψ (algebraMap P G.O c)) ∧
  ∀ s, ∃ f : Polynomial G.E, f.Monic ∧ (∀ i, f.coeff i ∈ Subfield.closure
      (Set.range (fun c : k => G.ψ (algebraMap P G.O (algebraMap k P c))) ∪
        Set.range fun m => G.ψ (β m))) ∧ f.eval (b s) = 0 ∧ f.Separable
def window {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) : Prop :=
  ∃ (a : ℕ) (C₀ t₀ : ℝ), 0 < C₀ ∧ 0 < t₀ ∧
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (μ : ℝ),
    AgreeOn G β T₁ T₂ → (∀ s, T₁ (b s) = T₂ (b s)) → 0 ≤ μ →
    (∀ T ∈ ({T₁, T₂} : Set (G.E →+* H)), ∀ x : H, ∃! z : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, T (G.ψ (G.u m)) ^ (I m : ℕ)) * z I ^ p ^ a ∧ ∀ I, ‖z I‖ ^ p ^ a ≤ Real.exp μ * ‖x‖) →
    ∀ c : ℝ, c < Real.exp t₀ → LengthLe G M T₁ T₂ c → LengthLe G M T₁ T₂ (Real.exp (C₀ * μ))
def IsSeparatedAt {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : G.E →+* H) (d : ℝ),
    d < 1 → partner G β d T₁ T₂ → (∀ s, T₁ (b s) = T₂ (b s)) → LengthLe G M T₁ T₂ c → T₁ = T₂
end

def ExistsGlobalFrame : Prop := ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P],
  LargeAction k P → Nonempty (GlobalFrame p j P)

def IsLinearlyCompact : Prop := ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P],
  Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P → ∀ (S : ℕ → Set (series j P)), (∀ n, (S n).Nonempty ∧ S (n + 1) ⊆ S n) →
    (∀ n, ∀ f ∈ S n, IsIntegral f) →
    (∀ n, ∀ f ∈ S n, ∀ g ∈ S n, ∀ h ∈ S n, ∀ c : P, ‖c‖ ≤ 1 → f + c • (g - h) ∈ S n) →
    (∀ n (f : series j P), (∀ T : Finset (Fin j →₀ ℕ), ∃ g ∈ S n, ∀ I ∈ T, coeff I g = coeff I f) → f ∈ S n) →
    (⋂ n, S n).Nonempty

def HasPropertyEverywhere (Y : ∀ {j : ℕ} {P : Type u} [NormedField P] [Algebra k P] (G : GlobalFrame p j P),
    (Fin j → G.O) → Prop) : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (G : GlobalFrame p j P)
    (β : Fin j → G.O), PropertyDatum k p G β → Y G β

def fiber {j : ℕ} {P : Type u} [NormedField P] (β : Fin j → series j P) : Set (Fin j → P) :=
  {a | IsInDomain a ∧ ∀ m, evalAt a (β m) = constantCoeff (β m)}

def BreaksDeckGroup : Prop := HasPropertyEverywhere k p fun {j P _ _} G β =>
  ∀ a ∈ fiber (fun m => (β m : series j P)), a ≠ 0 → ∃ (Δ : Set (Fin j → series j P)) (ρ : ℝ), ρ ≤ ‖a‖ ∧
    Δ.Finite ∧ (fun m => X m) ∈ Δ ∧ Δ ≠ {fun m => X m} ∧
    (∀ δ, δ ∈ Δ ↔ IsAutomorphism δ ∧ (∀ m, supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, comparison δ (β m : series j P) = β m) ∧
    (∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m) ∧
    AllHomsAgree k (fun m => (β m : series j P)) Δ

def ExistsReduction : Prop := HasPropertyEverywhere k p fun {_ _ _ _} G β =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E), IsFramed G β k M b →
    window G β M b → IsSeparatedAt G β M b 1 → ∃ c : ℝ, 1 < c ∧ IsSeparatedAt G β M b c

def HasPropertyOfFinite : Prop := HasPropertyEverywhere k p fun {j P _ _} G β =>
  ∀ (m₀ r : ℕ) (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (c : ℝ), IsFramed G β k M b →
    window G β M b → 1 < c → IsSeparatedAt G β M b c → (fiber fun m => (β m : series j P)).Finite

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
