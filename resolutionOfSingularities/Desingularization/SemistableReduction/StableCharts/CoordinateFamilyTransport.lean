import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FlowStabilization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FormalFlowExtendsToGauss : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, 0 < r i ∧ r i ≤ 1) → IsGaussTuple (normValuation Ω) L.val b r →
  ∃ A' : FormalFlow (adjoinTuple L b), A.ExtendsTo le_sup_left (Set.range b) A' ∧ A'.radius = A.radius ∧ ((A'.lawc : Ω) = A.lawc) ∧ (A'.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range b)) ∧
    (∀ t, A.IsNormNonincreasingOnDisc t → (A'.IsTight t ↔ A.IsTight t)) ∧ ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N) (Φ : IsometricFamily L a) (Φ' : IsometricFamily (adjoinTuple L b) a),
      IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1 → IsFormalFlowFamily A z j Φ → (∃ f : L, (f : Ω) = z) → ‖z‖ < 1 → (∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L a), Φ'.g f = Φ.g f) →
      (∀ i, Φ'.g (b i) = b i) → IsFormalFlowFamily A' z j Φ'

def CoordinateFamilyTransport : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (Q : L →ₐ[k] Ω), (∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) → ‖Q A.lawc‖ ≤ 1 →
  ∃ A' : FormalFlow Q.fieldRange, A.IsTransport Q rfl A' ∧
    (∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) L B → (A.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      (A'.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) ((B.comap L.val).map Q)) ∧ ∀ (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : IsometricFamily L a)
    (Φ₁ : IsometricFamily Q.fieldRange a) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω),
    IsFormalFlowFamily A z' j Φ → (A.Sg : Set Ω) ⊆ S → (∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S) → (z' : Ω) ∈ S → ‖(z' : Ω)‖ < 1 →
    (∀ i, a i ∈ S) → (∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S) →
    (∀ s : S, ‖π s‖ ≤ 1) → (∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1) → (∀ i (s : S), (s : Ω) = a i → π s = a i) →
    (∀ (f : L) (s : S), (f : Ω) = s → π s = Q f) →
    (∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s) →
    (∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) →
    IsFormalFlowFamily A' (Q z') j Φ₁

def ExistsLetterOfCoordinateFamilyNotTight : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω) (A : FormalFlow L)
  (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : IsometricFamily L a), IsGaussTuple (normValuation Ω) L.val a 1 → IsFormalFlowFamily A z' j Φ →
  A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊ → ‖(z' : Ω)‖ < 1 → ¬ A.IsTight ‖(z' : Ω)‖₊ → ∃ ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) L) Ω 1, IsLetterOfFamily Φ j ℓ ∧
    ∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : L), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (ℓ.act P s f)

def StableAtOfTorusComposite : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω) (m : ℕ)
  (b : Fin m → Ω) (N : ℕ) (a : Fin N → Ω) (C : MonomialChart (normValuation Ω) (adjoinTuple L b)), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1 →
  (∀ i, ∃ Φ : IsometricFamily (adjoinTuple L b) a, Φ.IsTorus L b i ∧ StableAt C a Φ.g) →
  ∀ g : Ω ≃ₐ[k] Ω, IsTorusAction (L : Set Ω) (Set.range b) a g → (∀ f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple L b) a), g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple L b) a)) →
    StableAt C a g

def ExistsStartFamilyGaussOverField : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (jT : ℕ) (T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ), Algebra.EssFiniteType k K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasLocalMonomializationAtAllEmbeddings (normValuation _) K₀ →
  ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)), K = adjoinTuple K₀ T → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → HasLocalMonomialization (normValuation _) K → IsFullValuation (normValuation _) K →
  HasPosCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (j₀ : Fin N), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ), adjoinTuple K a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∃ (u : Desingularization.AbsorbingWords.RealHahnSeries κ) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ IsGaussTuple (normValuation _) M.val ![u] ![r] ∧ ∃ Φ : IsometricFamily (adjoinTuple K ![u]) a,
    Nonempty (Desingularization.SemistableReduction.EquivariantActions.AdditiveActionData Φ j₀) ∧ Φ.IsGroupLaw ∧ Φ.IsGradedTrivial ∧ Φ.g u = u ∧ ∀ i, Φ.g (T i) = T i

end Desingularization.SemistableReduction.FormalFlows
