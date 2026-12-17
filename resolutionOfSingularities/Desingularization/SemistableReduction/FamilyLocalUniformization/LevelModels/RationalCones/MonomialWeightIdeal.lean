import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.TriangulationIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.FormUniformizer
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk]

open Classical in
noncomputable def monomialWeightIdeal (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
    (c k : ℕ) (cellAt : Subalgebra g.vE.integer K → Fin n) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K := fun R =>
  if Desingularization.SemistableReduction.LevelSubrings.IsVertical g R then Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R ∧ ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T (cellAt R), ∀ w ∈ s, (c : ℤ) * (ω (cellAt R) w + k) ≤ ev (cellAt R) m w}
  else (R : Set K)

theorem isTriangulationIdeal_monomialWeightIdeal (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K)
    (L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ)))
    (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ) (c k : ℕ) (cellAt : Subalgebra g.vE.integer K → Fin n)
    (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal V L₂ L T ω c k cellAt ev (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g L₂ L T ω c k cellAt ev) := by
  intro R _
  exact ⟨fun hv => by simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_neg hv], fun hv => by simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal, if_pos hv]⟩

theorem mem_range_embedding_of_le {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (hL : L₂ ≤ L) {x : K}
    (hx : x ∈ Set.range L₂.incl) : x ∈ Set.range L.incl := by
  have h2 : L₂.incl.fieldRange ≤ L.incl.fieldRange :=
    (show (L₂.E, L₂.incl.fieldRange) ≤ (L.E, L.incl.fieldRange) from hL).2
  obtain ⟨y, rfl⟩ := hx
  exact h2 ⟨y, rfl⟩

theorem baseChangeSubalgebra_comapSubalgebra_le_of_valuationInteger {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) :
    L.baseChangeSubalgebra (L.comapSubalgebra A) ≤ A :=
  Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)

theorem isChartDefinedOver_mono {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (hL : L₂ ≤ L)
    {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L₂ A) : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := by
  unfold Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver at *
  apply le_antisymm _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeSubalgebra_comapSubalgebra_le_of_valuationInteger L A)
  rw [hA]
  apply Algebra.adjoin_le
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le hL ⟨y, rfl⟩
  have hyA : L₂.incl y ∈ L₂.baseChangeSubalgebra (L₂.comapSubalgebra A) := Algebra.subset_adjoin ⟨y, hy, rfl⟩
  rw [← hA] at hyA
  refine Algebra.subset_adjoin ⟨z, ?_, hz⟩
  show L.incl z ∈ L₂.baseChangeSubalgebra (L₂.comapSubalgebra A)
  rw [← hA, hz]
  exact hyA

theorem spaceIsOfLevel_mono {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (hL : L₂ ≤ L)
    {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L₂ V) : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L V := by
  obtain ⟨s, hs, hA, hVs⟩ := hV
  exact ⟨s, hs, fun A hA' => ⟨(hA A hA').1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isChartDefinedOver_mono hL (hA A hA').2⟩, hVs⟩
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk]

def MonomialIdealCoherentAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (k : ℕ),
      (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)) ∧
        Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn (L i) (V i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i))
end

def MonomialIdealCoherent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialIdealCoherentAt g

theorem existsCoherentMonomialIdeal_of_monomialIdealCoherent (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialIdealCoherent.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentMonomialIdeal.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L hL2 hS hO hRam
  obtain ⟨k, hk⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nat_weight_add_nonneg T ω
  have hI : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)) :=
    fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isTriangulationIdeal_monomialWeightIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
  have hJ := hC p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk
  refine ⟨k, fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i), hk, hI, fun i => ⟨(hJ i).1, ?_,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMonomialIdeal_of_isTriangulationIdeal (hI i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_spanImage_of_isTriangulationIdeal (hI i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono (hRam.1 i) (hS.2.1 i).1, (hJ i).2⟩⟩
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isCosupportedIn_of_isTriangulationIdeal g hL2 hS hO hRam hI i

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
