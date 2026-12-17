import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartOverPolynomial
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def levelAdjoinBaseField (L : FunctionFieldForm g K) {c d : ℕ} (ys : Fin c → L.FormField) (Ws : Fin d → L.FormField) : Subalgebra L.valuation.integer L.FormField :=
  Algebra.adjoin L.valuation.integer (Set.range (algebraMap L.E L.FormField) ∪ Set.range ys ∪ Set.range Ws)

theorem exists_uniformizer_eq_pow_mul_unit {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) : ∃ n : ℕ, ∃ u ∈ L.E, g.vE u = 1 ∧ g.π = L.ϖ ^ n * u := by
  classical
  have hex : ∃ N : ℕ, ¬ ∃ y ∈ L.E, g.vE y ≤ 1 ∧ g.π = L.ϖ ^ N * y := by
    have h0 : 0 < g.vE g.π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff g.vE).2 g.π_ne)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h0 L.lt
    refine ⟨N, ?_⟩
    rintro ⟨y, -, hy, he⟩
    have : g.vE g.π ≤ g.vE L.ϖ ^ N := by
      rw [he, map_mul, map_pow]
      exact mul_le_of_le_one_right' hy
    exact absurd hN (not_lt.2 this)
  have hspec := Nat.find_spec hex
  have hN0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hspec
    exact hspec ⟨g.π, L.pim, g.π_lt.le, by simp⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hmin := Nat.find_min hex (show n < Nat.find hex by omega)
  rw [not_not] at hmin
  obtain ⟨y, hy, hy1, he⟩ := hmin
  refine ⟨n, y, hy, ?_, he⟩
  by_contra hne
  obtain ⟨z, hz, hz1, hyz⟩ := L.unif y hy (lt_of_le_of_ne hy1 hne)
  rw [hn] at hspec
  exact hspec ⟨z, hz, hz1, by rw [he, hyz, pow_succ]; ring⟩

theorem not_isVertical_of_isUnitIn_uniformizerForm (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) L.uniformizerForm) : ¬ IsVertical g R := by
  intro hV
  apply hV.2
  obtain ⟨n, u, hu, hu1, he⟩ := exists_uniformizer_eq_pow_mul_unit L.toDiscreteSubfieldOver
  have hϖ : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
    have h2 : L.incl L.uniformizerForm⁻¹ ∈ R := h.2.2
    rwa [map_inv₀, L.inclusion_uniformizerForm] at h2
  have hu' : (algebraMap g.Eb K u)⁻¹ ∈ R := by
    have h1 : g.vE u⁻¹ ≤ 1 := by rw [map_inv₀, hu1, inv_one]
    have h2 : (algebraMap g.Eb K u)⁻¹ = algebraMap g.vE.integer K ⟨u⁻¹, h1⟩ := by
      rw [← map_inv₀]; rfl
    rw [h2]; exact R.algebraMap_mem _
  refine ⟨hV.1, (map_ne_zero _).2 g.π_ne, ?_⟩
  rw [he, map_mul, map_pow, mul_inv, ← inv_pow]
  exact R.mul_mem (R.pow_mem hϖ n) hu'

theorem exists_le_forall_fin_of_eventually : ∀ (n : ℕ) (P : Fin n → FunctionFieldForm g K → Prop), (∀ k L₀, ∃ L₁, L₀ ≤ L₁ ∧ ∀ L, L₁ ≤ L → P k L) →
      ∀ L₀ : FunctionFieldForm g K, ∃ L₁, L₀ ≤ L₁ ∧ ∀ L, L₁ ≤ L → ∀ k, P k L
  | 0, _, _, L₀ => ⟨L₀, le_rfl, fun _ _ k => k.elim0⟩
  | n + 1, P, h, L₀ => by
    obtain ⟨L₁, h01, h1⟩ := exists_le_forall_fin_of_eventually n (fun k => P k.succ) (fun k => h k.succ) L₀
    obtain ⟨L₂, h12, h2⟩ := h 0 L₁
    refine ⟨L₂, le_trans h01 h12, fun L hL k => ?_⟩
    induction k using Fin.cases with
    | zero => exact h2 L hL
    | succ k => exact h1 L (le_trans h12 hL) k
end

def EtaleChartPointsGoodAtLargeLevels : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g → ∀ (K : Type u) [Field K] [Algebra g.Eb K]
    (B : Subalgebra g.vE.integer K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K), IsEtaleChartOverPolynomial B c d y W →
    ∀ L₀ : FunctionFieldForm g K, ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L → ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates L.groundConstantIdeal (L.restrictSubalgebra R)

def EtaleChartDescendsAtLargeLevels : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (B : Subalgebra g.vE.integer K) (c d : ℕ) (y : Fin c → K) (W : Fin d → K), IsEtaleChartOverPolynomial B c d y W →
    ∀ L₀ : FunctionFieldForm g K, ∃ L₁ : FunctionFieldForm g K, L₀ ≤ L₁ ∧ ∀ L : FunctionFieldForm g K, L₁ ≤ L →
      ∃ (ys : Fin c → L.FormField) (Ws : Fin d → L.FormField) (T : Finset L.FormField), L.incl ∘ ys = y ∧ L.incl ∘ Ws = W ∧
        B = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.FormField)) ∧
        ∃ h : levelAdjoinBaseField L ys Ws ≤ Algebra.adjoin L.valuation.integer (T : Set L.FormField),
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (levelAdjoinBaseField L ys Ws) (Algebra.adjoin L.valuation.integer (T : Set L.FormField)) h

def EtaleChartDescendsToLevel : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (B : Subalgebra g.vE.integer K) (c d : ℕ) (ys : Fin c → L.FormField) (Ws : Fin d → L.FormField)
    (hB : IsEtaleChartOverPolynomial B c d (L.incl ∘ ys) (L.incl ∘ Ws)) (Sg Ys : Finset L.FormField)
    (S : Set (adjoinBaseField g (L.incl ∘ ys) (L.incl ∘ Ws))) (Y : Set B),
    (∀ z ∈ Sg, ∃ e ∈ L.E, L.incl z = algebraMap g.Eb K e) →
    (∀ p ∈ S, (p : K) ∈ Subring.closure (L.incl '' ((Sg : Set L.FormField) ∪ Set.range ys ∪ Set.range Ws))) →
    (∀ b ∈ Y, ∃ z ∈ Ys, L.incl z = b) → (∀ z ∈ Ys, ∃ b ∈ Y, (b : K) = L.incl z) →
    Subring.closure (Set.range (Subalgebra.inclusion hB.le).toRingHom ∪ Y) = ⊤ →
    (∀ (P₀ : Type u) [CommRing P₀] (i : P₀ →+* adjoinBaseField g (L.incl ∘ ys) (L.incl ∘ Ws)), Function.Injective i → S ⊆ Set.range i →
      ∃ (B' : Type u) (_ : CommRing B') (t' : P₀ →+* B') (φ : B' →+* B), t'.Etale ∧
        φ.comp t' = (Subalgebra.inclusion hB.le).toRingHom.comp i ∧ Function.Injective φ ∧
        (∀ y ∈ Y, y ∈ Set.range φ) ∧
        ∀ z, φ z ∈ Subring.closure (Set.range ((Subalgebra.inclusion hB.le).toRingHom.comp i) ∪ Y)) →
    ∃ T : Finset L.FormField, B = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.FormField)) ∧
      ∃ h : levelAdjoinBaseField L ys Ws ≤ Algebra.adjoin L.valuation.integer (T : Set L.FormField),
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (levelAdjoinBaseField L ys Ws) (Algebra.adjoin L.valuation.integer (T : Set L.FormField)) h

def AdjoinLevelGeneratorsIsChart : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (B : Subalgebra g.vE.integer K) (T : Finset L.FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart B → B = Algebra.adjoin g.vE.integer (L.incl '' (T : Set L.FormField)) →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (Algebra.adjoin L.valuation.integer (T : Set L.FormField)) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B, L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Algebra.adjoin L.valuation.integer (T : Set L.FormField))

end Desingularization.SemistableReduction.LevelIdeals
