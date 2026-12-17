import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiniteClopenCondition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Arc
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

def iso {E F : Type u} [NormedField E] [NormedField F] (f : E → F) : Prop := ∀ x, ‖f x‖ = ‖x‖

structure IsMaximallyComplete (P : Type u) [NormedField P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r

def universalExtension : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximallyComplete P → ∀ (M : Subfield P) (σ : M →+* P),
    (∀ x, ‖σ x‖ = ‖(x : P)‖) →
    ((ℵ₀ < #(residue P) ∧ #M < #(residue P)) ∨ Set.range σ = (M : Set P)) →
    ∃ g : P ≃+* P, iso g ∧ ∀ x : M, g x = σ x

def universalEmbedding : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximallyComplete P →
    ∀ (M E : Type u) [NormedField M] [NormedField E] [IsUltrametricDist E] (i : M →+* P) (j : M →+* E),
      iso i → iso j → ℵ₀ < #(residue P) → #E < #(residue P) → ∃ ι : E →+* P, iso ι ∧ ∀ x, ι (j x) = i x

def tensorMul : Prop :=
  ∀ (P E N : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [NormedField N] [IsUltrametricDist N] (i : P →+* E) (j : P →+* N), IsMaximallyComplete P → iso i → iso j →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (a : E →+* H) (b : N →+* H),
      iso a ∧ iso b ∧ (∀ c, a (i c) = b (j c)) ∧ #H ≤ max ℵ₀ (max #E #N) ∧
      ∀ (r : ℕ) (x : Fin r → E), (∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', i (c s') * x s'‖) →
        ∀ (c : Fin r → N) s, ‖c s‖ ≤ ‖∑ s', b (c s') * a (x s')‖

variable (k : Type u) [Field k] (p : ℕ)

def largeExtension : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [Algebra k E], ∀ c : Cardinal.{u},
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (i : E →ₐ[k] Q),
      LargeAction k Q ∧ iso i ∧ c < #(residue Q)

structure IsTaylorSeries {σ : Type} {E : Type u} [NormedField E] (u : σ → E) (T : E →+* MvPowerSeries σ E) :
    Prop where
  const : ∀ x, constantCoeff (T x) = x
  gen : ∀ m, T (u m) = C (u m) + X m
  le : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖

def taylorExpansion : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (σ : Type) [Fintype σ] [DecidableEq σ]
    (u : σ → E), IsOrthogonalBasis p u → ∃! T : E →+* MvPowerSeries σ E, IsTaylorSeries u T

def unitSubgroup : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (σ : Type) [Fintype σ] [DecidableEq σ]
    (u : σ → E), IsOrthogonalBasis p u →
    ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] (φ : E →+* R), (∀ x, ‖φ x‖ ≤ ‖x‖) →
      (∀ (φ' : E →+* R) (c : ℝ), c < 1 → (∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) → (∀ m, φ' (u m) = φ (u m)) →
        φ' = φ) ∧
      (CompleteSpace R → ∀ (T : E →+* MvPowerSeries σ E), IsTaylorSeries u T → ∀ (z : σ → R) (c : ℝ), 0 ≤ c →
        c < 1 → (∀ m, ‖z m‖ ≤ c) → ∃ φ' : E →+* R, (∀ m, φ' (u m) = φ (u m) + z m) ∧
          (∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) ∧
          ∀ x, HasSum (fun I : σ →₀ ℕ => φ (coeff I (T x)) * I.prod fun m e => z m ^ e) (φ' x))

section
variable {k} {L P : Type u} [Field L] [Algebra k L] [NormedField P] [Algebra k P]

structure IsContraction {σ : Type} (B : IntermediateField k L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries σ P) : Prop where
  const : ∀ h, constantCoeff (Ψ h) = η h
  contr : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖
  cst : ∀ b ∈ B, Ψ b = C (η b)

noncomputable def linearPart {σ : Type} [Fintype σ] [DecidableEq σ] (f : σ → MvPowerSeries σ P) : P :=
  Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (f a))

structure IsFibration {σ : Type} [Fintype σ] [DecidableEq σ] (B : IntermediateField k L) (y : σ → L)
    (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries σ P) : Prop where
  ctr : IsContraction B η Ψ
  et : linearPart (fun a => Ψ (y a)) ≠ 0
  univ : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), iso i →
    ∀ (σ' : Type) [Fintype σ'] (Ψ' : L →ₐ[k] MvPowerSeries σ' Q), IsContraction B (i.comp η) Ψ' →
      ∃ τ : σ → MvPowerSeries σ' Q, (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ∀ h, Ψ' h = subst τ (map (i : P →+* Q) (Ψ h))

def IsRelativelySeparating {σ : Type} (B : IntermediateField k L) (y : σ → L) : Prop :=
  AlgebraicIndependent B y ∧ ∀ g : L, IsSeparable (IntermediateField.adjoin B (Set.range y)) g
end

def valuationCompatibleFiber : Prop :=
  ∀ (L P : Type u) [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] (n : ℕ)
    (η : L →ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries (Fin n) P), IsValuationCompatible p η Φ →
    (∀ t : Fin n → L, IsSeparatingBasis k t → IsFibration ⊥ t η Φ) ∧
    ∀ (j : ℕ) (b : basisSet n j → L) (y : valuationVector n j → L), IsRelativelySeparating (⊥ : IntermediateField k L) (Sum.elim b y) →
      (∀ m, SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ (b m))) →
      ∃ Ψ : L →ₐ[k] MvPowerSeries (valuationVector n j) P, (∀ h, Ψ h = fiber (j := j) (Φ h)) ∧
        IsFibration (IntermediateField.adjoin k (Set.range b)) y η Ψ

def ForAllFibrations (X : ∀ {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {m : ℕ}, IntermediateField k L → (Fin m → L) → (L →ₐ[k] P) →
    (L →ₐ[k] MvPowerSeries (Fin m) P) → Prop) : Prop :=
  ∀ (L P : Type u) [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] (m : ℕ)
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P),
    LargeAction k P → IsRelativelySeparating B y → IsFibration B y η Ψ → X B y η Ψ

def fiberVolume : Prop := ForAllFibrations k fun {L P _ _ _ _ _ m} B y η Ψ =>
  (∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), iso i →
    ∃ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) ∧
      IsFibration B y (i.comp η) Ψ') ∧
  (∀ y' : Fin m → L, IsRelativelySeparating B y' → IsFibration B y' η Ψ) ∧
  (∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) P, IsContraction B η Ψ' →
    ‖linearPart fun a => Ψ' (y a)‖ ≤ ‖linearPart fun a => Ψ (y a)‖ ∧
    (‖linearPart fun a => Ψ (y a)‖ ≤ ‖linearPart fun a => Ψ' (y a)‖ → IsFibration B y η Ψ')) ∧
  (B = ⊥ → ∀ Φ : L →ₐ[k] MvPowerSeries (Fin m) P, IsValuationCompatible p η Φ → IsValuationCompatible p η Ψ)

def fiberHom : Prop := ForAllFibrations k fun {L P _ _ _ _ _ m} B y η Ψ =>
  GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian fun a => Ψ (y a)) ∧
  ∀ a : Fin m → P, GlobalFrames.IsInDomain a → ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
    (Ψa : L →ₐ[k] MvPowerSeries (Fin m) P), MemValueGroup g ∧ (∀ h, g (η h) = evalAt a (Ψ h)) ∧
    GlobalFrames.IsAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
    (∀ h, GlobalFrames.comparison τ (Ψ h) = map (g : P →+* P) (Ψ h)) ∧
    (∀ h, Ψa h = GlobalFrames.comparison (fun l => C (a l) + X l) (Ψ h)) ∧ IsFibration B y ((g : P →ₐ[k] P).comp η) Ψa

def genericFiber : Prop := ForAllFibrations k fun {L P _ _ _ _ _ m} B y η Ψ =>
  ∀ (O : Subalgebra P (MvPowerSeries (Fin m) P)) (_hO : ∀ f, f ∈ O ↔ IsBounded f) (hΨ : ∀ h, Ψ h ∈ O)
    (hX : ∀ l, X l ∈ O) (E : Type u) [NormedField E] [IsUltrametricDist E] (ψ : O →+* E) (m' : ℕ)
    (z' : Fin m' → E) (T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E),
    (∀ f : O, ‖ψ f‖ = supNorm (f : MvPowerSeries (Fin m) P)) →
    IsOrthogonalBasis p (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') → IsTaylorSeries (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T →
    (∀ f : O, SupportedIn (Set.range Sum.inl) (T (ψ f))) ∧ (∀ h, ‖ψ ⟨Ψ h, hΨ h⟩‖ = ‖η h‖) ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (ξ : E →+* Q) (i : P →ₐ[k] Q)
      (g : Q ≃ₐ[k] Q), LargeAction k Q → iso ξ → iso g → (∀ c, ξ (ψ (algebraMap P O c)) = i c) →
      (∀ h, g (i (η h)) = ξ (ψ ⟨Ψ h, hΨ h⟩)) →
      ∃ (η₁ : L →ₐ[k] Q) (Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q), (∀ h, η₁ h = ξ (ψ ⟨Ψ h, hΨ h⟩)) ∧
        (∀ h I, coeff I (Ψ₁ h) = ξ (coeff (Finsupp.mapDomain Sum.inl I) (T (ψ ⟨Ψ h, hΨ h⟩)))) ∧
        IsFibration B y η₁ Ψ₁

def IsBoundedTaylorSeries {j : ℕ} {P : Type u} [NormedField P] (β : Fin j → GlobalFrames.series j P)
    (T : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j) (GlobalFrames.series j P)) : Prop :=
  (∀ f, constantCoeff (T f) = f) ∧ ∀ m, T (β m) = C (β m) + X m

def hullNeighborhood : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β : Fin j → GlobalFrames.series j P),
    LargeAction k P → (∀ m, IsBounded (β m)) → GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β) → GlobalFrames.AllHomsAgree k β ∅ →
    (∃! T, IsBoundedTaylorSeries β T) ∧ ∀ T, IsBoundedTaylorSeries β T → (∀ f K, IsBounded f → IsBounded (coeff K (T f))) ∧
      ∀ (𝒦 : Set (Fin j →₀ ℕ)) (K : Fin j →₀ ℕ) (c : ℝ),
        (∀ f, GlobalFrames.IsIntegral f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ‖constantCoeff (coeff K (T f))‖ ≤ c) →
        ∀ f, GlobalFrames.IsIntegral f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ∀ I, ‖coeff I (coeff K (T f))‖ ≤ c

end Desingularization.SemistableReduction.RegularModels.HullDynamics
