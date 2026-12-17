import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.TangentModels
import Desingularization.LogResolution.UniformizationStates.ClopenDiagonalNeighborhood
import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.DeckTransformations

def CardLtResidueField {P : Type u} [NormedField P] [IsUltrametricDist P] (S : Set P) : Prop :=
  Cardinal.mk S < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)

end Desingularization.LogResolution.DeckTransformations

namespace Desingularization.LogResolution.FiberSystems

def IsIsometric {E F : Type u} [NormedField E] [NormedField F] (f : E → F) : Prop := ∀ x, ‖f x‖ = ‖x‖

structure IsMaximalValuedField (P : Type u) [NormedField P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.AbsorbingWords.SphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r

def IsometryExtends : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximalValuedField P → ∀ (M : Subfield P) (σ : M →+* P),
    (∀ x, ‖σ x‖ = ‖(x : P)‖) →
    ((ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∨ Set.range σ = (M : Set P)) →
    ∃ g : P ≃+* P, IsIsometric g ∧ ∀ x : M, g x = σ x

def SmallExtensionEmbeds : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximalValuedField P →
    ∀ (M E : Type u) [NormedField M] [NormedField E] [IsUltrametricDist E] (i : M →+* P) (j : M →+* E),
      IsIsometric i → IsIsometric j → ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) → #E < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) → ∃ ι : E →+* P, IsIsometric ι ∧ ∀ x, ι (j x) = i x

def TensorNormMultiplicative : Prop :=
  ∀ (P E N : Type u) [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
    [NormedField N] [IsUltrametricDist N] (i : P →+* E) (j : P →+* N), IsMaximalValuedField P → IsIsometric i → IsIsometric j →
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (a : E →+* H) (b : N →+* H),
      IsIsometric a ∧ IsIsometric b ∧ (∀ c, a (i c) = b (j c)) ∧ #H ≤ max ℵ₀ (max #E #N) ∧
      ∀ (r : ℕ) (x : Fin r → E), (∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', i (c s') * x s'‖) →
        ∀ (c : Fin r → N) s, ‖c s‖ ≤ ‖∑ s', b (c s') * a (x s')‖

variable (k : Type u) [Field k] (p : ℕ)

def ExistsBigIsometricExtension : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [Algebra k E],
    (∀ c : k, c ≠ 0 → ‖algebraMap k E c‖ = 1) → ∀ c : Cardinal.{u},
    ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (i : E →ₐ[k] Q),
      Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ IsIsometric i ∧ c < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q)

structure IsTaylorMap {σ : Type} {E : Type u} [NormedField E] (u : σ → E) (T : E →+* MvPowerSeries σ E) :
    Prop where
  const : ∀ x, constantCoeff (T x) = x
  gen : ∀ m, T (u m) = C (u m) + X m
  le : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖

def ExistsUniqueTaylorMap : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (σ : Type) [Fintype σ] [DecidableEq σ]
    (u : σ → E), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → ∃! T : E →+* MvPowerSeries σ E, IsTaylorMap u T

def RingHomUniqueAndDisplaced : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] (σ : Type) [Fintype σ] [DecidableEq σ]
    (u : σ → E), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u →
    ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] (φ : E →+* R), (∀ x, ‖φ x‖ ≤ ‖x‖) →
      (∀ (φ' : E →+* R) (c : ℝ), c < 1 → (∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) → (∀ m, φ' (u m) = φ (u m)) →
        φ' = φ) ∧
      (CompleteSpace R → ∀ (T : E →+* MvPowerSeries σ E), IsTaylorMap u T → ∀ (z : σ → R) (c : ℝ), 0 ≤ c →
        c < 1 → (∀ m, ‖z m‖ ≤ c) → ∃ φ' : E →+* R, (∀ m, φ' (u m) = φ (u m) + z m) ∧
          (∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) ∧
          ∀ x, HasSum (fun I : σ →₀ ℕ => φ (coeff I (T x)) * I.prod fun m e => z m ^ e) (φ' x))

section
variable {k} {L P : Type u} [Field L] [Algebra k L] [NormedField P] [Algebra k P]

structure IsContractingPolydisc {σ : Type} (B : IntermediateField k L) (η : L →ₐ[k] P)
    (Ψ : L →ₐ[k] MvPowerSeries σ P) : Prop where
  const : ∀ h, constantCoeff (Ψ h) = η h
  contr : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖
  cst : ∀ b ∈ B, Ψ b = C (η b)

noncomputable def jacobianAtOrigin {σ : Type} [Fintype σ] [DecidableEq σ] (f : σ → MvPowerSeries σ P) : P :=
  Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (f a))

structure IsFiberSystem {σ : Type} [Fintype σ] [DecidableEq σ] (B : IntermediateField k L) (y : σ → L)
    (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries σ P) : Prop where
  ctr : IsContractingPolydisc B η Ψ
  et : jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0
  univ : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), IsIsometric i →
    ∀ (σ' : Type) [Fintype σ'] (Ψ' : L →ₐ[k] MvPowerSeries σ' Q), IsContractingPolydisc B (i.comp η) Ψ' →
      ∃ τ : σ → MvPowerSeries σ' Q, (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ∀ h, Ψ' h = subst τ (map (i : P →+* Q) (Ψ h))

def IsRelativePBasis {σ : Type} [Fintype σ] [DecidableEq σ] (B : IntermediateField k L) (y : σ → L) : Prop :=
  ∃ (l : ℕ) (tb : Fin l → L), B = IntermediateField.adjoin k (Set.range tb) ∧ Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (Sum.elim tb y)
end

def VirtualCoordinatesIsFiberSystem : Prop :=
  ∀ (L P : Type u) [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] (n : ℕ)
    (η : L →ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries (Fin n) P), Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) →
    (∀ t : Fin n → L, IsSeparatingBasis k t → IsFiberSystem ⊥ t η Φ) ∧
    ∀ (j : ℕ) (b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → L) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → L), IsRelativePBasis (⊥ : IntermediateField k L) (Sum.elim b y) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ (b m))) →
      ∃ Ψ : L →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P, (∀ h, Ψ h = restrictToFiber (j := j) (Φ h)) ∧
        IsFiberSystem (IntermediateField.adjoin k (Set.range b)) y η Ψ

def ForallFiberSystems (X : ∀ {L P : Type u} [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {m : ℕ}, IntermediateField k L → (Fin m → L) → (L →ₐ[k] P) →
    (L →ₐ[k] MvPowerSeries (Fin m) P) → Prop) : Prop :=
  ∀ (L P : Type u) [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P] [Algebra k P] (m : ℕ)
    (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] P) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsRelativePBasis B y → IsFiberSystem B y η Ψ → Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) → X B y η Ψ

def FiberSystemBaseChangeAndVolume : Prop := ForallFiberSystems k fun {L P _ _ _ _ _ m} B y η Ψ =>
  (∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q), IsIsometric i →
    ∃ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) ∧
      IsFiberSystem B y (i.comp η) Ψ') ∧
  (∀ y' : Fin m → L, IsRelativePBasis B y' → IsFiberSystem B y' η Ψ) ∧
  (∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) P, IsContractingPolydisc B η Ψ' →
    ‖jacobianAtOrigin fun a => Ψ' (y a)‖ ≤ ‖jacobianAtOrigin fun a => Ψ (y a)‖ ∧
    (‖jacobianAtOrigin fun a => Ψ (y a)‖ ≤ ‖jacobianAtOrigin fun a => Ψ' (y a)‖ → IsFiberSystem B y η Ψ')) ∧
  (B = ⊥ → ∀ Φ : L →ₐ[k] MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ → Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Ψ)

def FiberSystemHomogeneous : Prop := ForallFiberSystems k fun {L P _ _ _ _ _ m} B y η Ψ =>
  Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Ψ (y a)) ∧
  ∀ a : Fin m → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
    (Ψa : L →ₐ[k] MvPowerSeries (Fin m) P), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Ψ h)) ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
    (∀ h, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Ψ h) = map (g : P →+* P) (Ψ h)) ∧
    (∀ h, Ψa h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) (Ψ h)) ∧ IsFiberSystem B y ((g : P →ₐ[k] P).comp η) Ψa

def GenericTaylorFiberSystem : Prop := ForallFiberSystems k fun {L P _ _ _ _ _ m} B y η Ψ =>
  ∀ (O : Subalgebra P (MvPowerSeries (Fin m) P)) (_hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hΨ : ∀ h, Ψ h ∈ O)
    (hX : ∀ l, X l ∈ O) (E : Type u) [NormedField E] [IsUltrametricDist E] (ψ : O →+* E) (m' : ℕ)
    (z' : Fin m' → E) (T : E →+* MvPowerSeries (Fin m ⊕ Fin m') E),
    (∀ f : O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) P)) →
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') → IsTaylorMap (Sum.elim (fun l => ψ ⟨X l, hX l⟩) z') T →
    (∀ f : O, Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range Sum.inl) (T (ψ f))) ∧ (∀ h, ‖ψ ⟨Ψ h, hΨ h⟩‖ = ‖η h‖) ∧
    ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (ξ : E →+* Q) (i : P →ₐ[k] Q)
      (g : Q ≃ₐ[k] Q), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q → IsIsometric ξ → IsIsometric g → (∀ c, ξ (ψ (algebraMap P O c)) = i c) →
      (∀ h, g (i (η h)) = ξ (ψ ⟨Ψ h, hΨ h⟩)) →
      ∃ (η₁ : L →ₐ[k] Q) (Ψ₁ : L →ₐ[k] MvPowerSeries (Fin m) Q), (∀ h, η₁ h = ξ (ψ ⟨Ψ h, hΨ h⟩)) ∧
        (∀ h I, coeff I (Ψ₁ h) = ξ (coeff (Finsupp.mapDomain Sum.inl I) (T (ψ ⟨Ψ h, hΨ h⟩)))) ∧
        IsFiberSystem B y η₁ Ψ₁

def IsTaylorExpansionInCoords {j : ℕ} {P : Type u} [NormedField P] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Prop :=
  (∀ f, constantCoeff (T f) = f) ∧ ∀ m, T (β m) = C (β m) + X m

def HasseDerivNormAtOriginEqSupNorm : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) → Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β ∅ →
    (∃! T, IsTaylorExpansionInCoords β T) ∧ ∀ T, IsTaylorExpansionInCoords β T → (∀ f K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) ∧
      ∀ (𝒦 : Set (Fin j →₀ ℕ)) (K : Fin j →₀ ℕ) (c : ℝ),
        (∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ‖constantCoeff (coeff K (T f))‖ ≤ c) →
        ∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ∀ I, ‖coeff I (coeff K (T f))‖ ≤ c

end Desingularization.LogResolution.FiberSystems
