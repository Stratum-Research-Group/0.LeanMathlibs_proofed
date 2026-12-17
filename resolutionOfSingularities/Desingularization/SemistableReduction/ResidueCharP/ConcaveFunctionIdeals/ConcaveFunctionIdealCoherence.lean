import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealMonomial
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealStratum
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk]

open Classical in
noncomputable def concaveFunctionIdeal (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (L₂ L : FunctionFieldForm g K)
    {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
    (c k : ℕ) (cellAt : Subalgebra g.vE.integer K → Fin n) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K := fun R =>
  if IsVertical g R then Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ levelMonomials L R ∧ ∃ m ∈ levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T (cellAt R), ∀ w ∈ s, (c : ℤ) * (ω (cellAt R) w + k) ≤ ev (cellAt R) m w}
  else (R : Set K)

theorem isConcaveFunctionIdeal_concaveFunctionIdeal (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K)
    (L₂ L : FunctionFieldForm g K) {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ)))
    (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ) (c k : ℕ) (cellAt : Subalgebra g.vE.integer K → Fin n)
    (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)) :
    IsConcaveFunctionIdeal V L₂ L T ω c k cellAt ev (concaveFunctionIdeal g L₂ L T ω c k cellAt ev) := by
  intro R _
  exact ⟨fun hv => by simp only [concaveFunctionIdeal, if_neg hv], fun hv => by simp only [concaveFunctionIdeal, if_pos hv]⟩

theorem mem_range_inclusion_mono {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ L : FunctionFieldForm g K} (hL : L₂ ≤ L) {x : K}
    (hx : x ∈ Set.range L₂.incl) : x ∈ Set.range L.incl := by
  have h2 : L₂.incl.fieldRange ≤ L.incl.fieldRange :=
    (show (L₂.E, L₂.incl.fieldRange) ≤ (L.E, L.incl.fieldRange) from hL).2
  obtain ⟨y, rfl⟩ := hx
  exact h2 ⟨y, rfl⟩

theorem baseChangeSubalgebra_restrictSubalgebra_le_self {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) :
    L.baseChangeSubalgebra (L.restrictSubalgebra A) ≤ A :=
  Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)

theorem isChartDefinedOverForm_mono {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ L : FunctionFieldForm g K} (hL : L₂ ≤ L)
    {A : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm L₂ A) : IsChartDefinedOverForm L A := by
  unfold IsChartDefinedOverForm at *
  apply le_antisymm _ (baseChangeSubalgebra_restrictSubalgebra_le_self L A)
  rw [hA]
  apply Algebra.adjoin_le
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz⟩ := mem_range_inclusion_mono hL ⟨y, rfl⟩
  have hyA : L₂.incl y ∈ L₂.baseChangeSubalgebra (L₂.restrictSubalgebra A) := Algebra.subset_adjoin ⟨y, hy, rfl⟩
  rw [← hA] at hyA
  refine Algebra.subset_adjoin ⟨z, ?_, hz⟩
  show L.incl z ∈ L₂.baseChangeSubalgebra (L₂.restrictSubalgebra A)
  rw [← hA, hz]
  exact hyA

theorem isCoveredByFormCharts_mono {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ L : FunctionFieldForm g K} (hL : L₂ ≤ L)
    {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : IsCoveredByFormCharts L₂ V) : IsCoveredByFormCharts L V := by
  obtain ⟨s, hs, hA, hVs⟩ := hV
  exact ⟨s, hs, fun A hA' => ⟨(hA A hA').1, isChartDefinedOverForm_mono hL (hA A hA').2⟩, hVs⟩
end
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk]

def ConcaveFunctionIdealCoherentAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) →
    ∀ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (k : ℕ),
      (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) → IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)) ∧
        IdealHasFormOnCharts (L i) (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i))
end

end Desingularization.SemistableReduction.LevelIdeals
