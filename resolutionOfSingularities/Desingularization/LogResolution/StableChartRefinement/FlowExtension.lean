import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartTheorem
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def FlowExtendsToGaussExtension : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i ∧ r i ≤ 1) → IsGaussTuple (normValuation Ω) L.val b r →
  ∃ A' : FormalFlow (adjoinTuple L b), A.IsExtensionTo le_sup_left (Set.range b) A' ∧ A'.radius = A.radius ∧ ((A'.lawc : Ω) = A.lawc) ∧ (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range b)) ∧
    (∀ κ, A.IsAffineOver κ → A'.IsAffineOver κ) ∧ (∀ t, A.NormNonincreasingOnDisc t → (A'.IsTightAt t ↔ A.IsTightAt t)) ∧ ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N) (Φ : AutomorphismFamily κg L a) (Φ' : AutomorphismFamily κg (adjoinTuple L b) a),
      IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1 → IsFlowFamily A z j Φ → (∃ f : L, (f : Ω) = z) → ‖z‖ < 1 → (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple L a), Φ'.g f = Φ.g f) →
      (∀ i, Φ'.g (b i) = b i) → IsFlowFamily A' z j Φ'

def FlowTransportsAlongEmbedding : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (Q : L →ₐ[k] Ω), (∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) → ‖Q A.lawc‖ ≤ 1 →
  ∃ A' : FormalFlow Q.fieldRange, A.IsPushforward Q rfl A' ∧ (A.IsAffineOver κg → A'.IsAffineOver (movedGround κg Q)) ∧
    (∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) L B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      (A'.Sg : Set Ω) = centerLocalization (normValuation Ω) ((B.comap L.val).map Q)) ∧ ∀ (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : AutomorphismFamily κg L a)
    (Φ₁ : AutomorphismFamily (movedGround κg Q) Q.fieldRange a) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω),
    IsFlowFamily A z' j Φ → (A.Sg : Set Ω) ⊆ S → (∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S) → (z' : Ω) ∈ S → ‖(z' : Ω)‖ < 1 →
    (∀ i, a i ∈ S) → (∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S) →
    (∀ s : S, ‖π s‖ ≤ 1) → (∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1) → (∀ i (s : S), (s : Ω) = a i → π s = a i) →
    (∀ (f : L) (s : S), (f : Ω) = s → π s = Q f) →
    (∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s) →
    (∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) →
    IsFlowFamily A' (Q z') j Φ₁

def FlowFamilyIsEntireLetter : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : AutomorphismFamily κg L a), A.IsAffineOver κg → IsValuedFunctionFieldOverGround κg L → IsGaussTuple (normValuation Ω) L.val a 1 → IsFlowFamily A z' j Φ →
  A.NormNonincreasingOnDisc ‖(z' : Ω)‖₊ → ‖(z' : Ω)‖ < 1 → ¬ A.IsTightAt ‖(z' : Ω)‖₊ → ∃ ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) L) Ω 1, IsLetterOfFamily Φ j ℓ ∧
    ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : L), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (ℓ.act P s f)

def TorusStability : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω) (m : ℕ)
  (b : Fin m → Ω) (N : ℕ) (a : Fin N → Ω) (C : ValuationChart (normValuation Ω) (adjoinTuple L b)), C.IsCenterOfFiniteType κg → IsSmallFiniteTypeOverGround κg L → 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1 →
  (∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple L b) a, Φ.IsTorusAction L b i ∧ IsStableAt κg C a Φ.g) →
  ∀ g : Ω ≃ₐ[k] Ω, IsTorusAction (L : Set Ω) (Set.range b) a g → (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple L b) a), g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple L b) a)) →
    IsStableAt κg C a g

def ExistsGaussStartVariable : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ),
  ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (jT : ℕ) (T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ), IsSmallFiniteTypeOverGround κg K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasLocalMonomializationAtThick κg (normValuation _) K₀ →
  ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), K = adjoinTuple K₀ T → IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation _) K → IsFull (normValuation _) K →
  CorankPos κg K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (j₀ : Fin N), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ), adjoinTuple K a ≤ M → IsSmall M →
  ∃ (u : Desingularization.AbsorbingWords.RealHahnSeries κ) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ IsGaussTuple (normValuation _) M.val ![u] ![r] ∧ ∃ Φ : AutomorphismFamily κg (adjoinTuple K ![u]) a,
    Nonempty (Desingularization.LogResolution.AdditiveWords.EntireAdditiveFamilyData Φ j₀) ∧ Φ.HasGroupLaw ∧ Φ.IsResiduallyTrivial ∧ Φ.g u = u ∧ ∀ i, Φ.g (T i) = T i

end Desingularization.LogResolution.PushedBall
