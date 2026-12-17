import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.VerticalSncPoints
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure IsLevelChart {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (S A' : Subalgebra kk L.formField) {ρ c d : ℕ} (x : Fin ρ → L.formFieldˣ)
    (Q₀ : AddSubmonoid (Fin ρ → ℤ)) (y : Fin c → L.formField) (W : Fin d → L.formField) (a : Fin ρ → ℕ) : Prop where
  chart : Desingularization.LogRegularModels.IsAffineChart A'
  pt : S ∈ Desingularization.LogRegularModels.spec A'
  nn : ∀ b, b ∈ Q₀ ↔ ∀ i, 0 ≤ b i
  et : ∃ h : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra x Q₀ y W ≤ A', Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleInclusion (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra x Q₀ y W) A' h
  tb : AlgebraicIndependent kk (Sum.elim (fun i => (x i : L.formField)) (Sum.elim y W))
  dim : Algebra.trdeg kk L.formField = (ρ + c + d : ℕ)
  pi : L.formUniformizer = ∏ i, (x i : L.formField) ^ a i
  pos : ∀ i, 0 < a i
  maxl : Desingularization.LogRegularModels.nonUnits S = Desingularization.LogRegularModels.spanIn S (Set.range (fun i => (x i : L.formField)) ∪ Set.range y)
  ovX : ∃ AX : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart AX ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec AX ⊆ X ∧ AX ≤ L.baseChangeSubalgebra A'

def LevelChartExistsAtVerticalPoint {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S →
    ∀ (C : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {L.formUniformizer})) (a : Fin C.r → ℕ) (i₁ : Fin C.r), (∀ b, b ∈ C.Q ↔ ∀ i, 0 ≤ b i) → a i₁ = 1 →
      Desingularization.LogRegularModels.IsUnitIn S (L.formUniformizer * (∏ i, (C.e i : L.formField) ^ a i)⁻¹) →
      ∃ (A' : Subalgebra kk L.formField) (x : Fin C.r → L.formFieldˣ), (∀ i, i ≠ i₁ → x i = C.e i) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L A.variety S A' x C.Q C.y C.W a

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

abbrev complementCard {ρ : ℕ} (i₁ : Fin ρ) : ℕ := Fintype.card {i : Fin ρ // i ≠ i₁}

noncomputable def complementIndex {ρ : ℕ} (i₁ : Fin ρ) (j : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁)) : Fin ρ := ((Fintype.equivFin {i : Fin ρ // i ≠ i₁}).symm j).1

noncomputable def uniformizerRoot (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (n : ℕ) : g.Ebˣ :=
  open Classical in if h : ∃ z : g.Ebˣ, (z : g.Eb) ^ n = L.ϖ then h.choose else 1

noncomputable def simplexVertices (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {ρ : ℕ} (a : Fin ρ → ℕ) (i₁ : Fin ρ) : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁ + 1) → Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → g.Ebˣ :=
  Fin.cons (fun _ => 1) (fun j => Function.update (fun _ => 1) j (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j))))

noncomputable def simplexMonoid (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {ρ : ℕ} (a : Fin ρ → ℕ) (i₁ : Fin ρ) : Set (g.Eb × (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → ℤ)) := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexVertices L a i₁)

noncomputable def complementCoordinates (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ρ : ℕ} (x : Fin ρ → L.formFieldˣ) (i₁ : Fin ρ) (j : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁)) : Kˣ :=
  Units.map (L.incl : L.formField →* K) (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j))

noncomputable def simplexChartAlgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A' : Subalgebra kk L.formField) {ρ : ℕ} (x : Fin ρ → L.formFieldˣ) (a : Fin ρ → ℕ) (i₁ : Fin ρ) :
    Subalgebra g.vE.integer K :=
  Algebra.adjoin g.vE.integer (L.incl '' (A' : Set L.formField) ∪ {f | ∃ q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L.toDiscretelyValuedSubfield a i₁, f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) q})
end

def SimplexChartAlgebraIsLogChart {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (S A' : Subalgebra kk L.formField) (ρ c d : ℕ) (x : Fin ρ → L.formFieldˣ) (Q₀ : AddSubmonoid (Fin ρ → ℤ))
    (y : Fin c → L.formField) (W : Fin d → L.formField) (a : Fin ρ → ℕ) (i₁ : Fin ρ), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L A.variety S A' x Q₀ y W a → a i₁ = 1 →
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart A.boundaryIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L.toDiscretelyValuedSubfield a i₁) (L.incl ∘ y) (L.incl ∘ W) (A.F.ϖ, 0)

def LogChartCoversFiber {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) (s : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B s →
    ∀ S ∈ B.F.X, L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S →
    ∀ (A' : Subalgebra kk L.formField) (ρ c d : ℕ) (x : Fin ρ → L.formFieldˣ) (Q₀ : AddSubmonoid (Fin ρ → ℤ))
    (y : Fin c → L.formField) (W : Fin d → L.formField) (a : Fin ρ → ℕ) (i₁ : Fin ρ), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L A.variety S A' x Q₀ y W a → a i₁ = 1 →
    (∀ z : A.K, IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) z → z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) →
    ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R (L.baseChangeLocalization S) → R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁)

def SimplexChartAlgebraEqLiftOfExponentsEqOne {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S A' : Subalgebra kk L.formField) (ρ c d : ℕ) (x : Fin ρ → L.formFieldˣ)
    (Q₀ : AddSubmonoid (Fin ρ → ℤ)) (y : Fin c → L.formField) (W : Fin d → L.formField) (a : Fin ρ → ℕ) (i₁ : Fin ρ), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a →
    (∀ i, a i = 1) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ = L.baseChangeSubalgebra A' ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ ≤ L.baseChangeLocalization S

theorem existsLogChartOfMultOne_of_levelChartExists {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hLv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChartExistsAtVerticalPoint g) (hUp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SimplexChartAlgebraIsLogChart g) (hCov : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartCoversFiber g) (hSs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SimplexChartAlgebraEqLiftOfExponentsEqOne g) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g := by
  intro A L B s hM S hS hpi hm
  by_cases hss : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt L.formUniformizer S
  · obtain ⟨C, hQ, hu⟩ := hss
    have hr : C.r ≠ 0 := by
      intro h0
      apply hpi.2
      have hp : (∏ i, (C.e i : L.formField)) = 1 := by
        rw [Finset.prod_eq_one]; intro i; exact (Fin.cast h0 i).elim0
      rw [hp, inv_one, mul_one] at hu
      exact hu
    obtain ⟨A', x, -, hG⟩ := hLv A L B s hM S hS hpi C (fun _ => 1) ⟨0, Nat.pos_of_ne_zero hr⟩ hQ rfl (by simpa using hu)
    have hL := hUp A L S A' _ _ _ x C.Q C.y C.W _ ⟨0, Nat.pos_of_ne_zero hr⟩ hG rfl
    exact ⟨_, _, _, _, _, _, _, _, _, hL, hCov A L B s hM S hS hpi A' _ _ _ x C.Q C.y C.W _ _ hG rfl hL.1.2.2,
      fun _ => (hSs A.K A.variety L S A' _ _ _ x C.Q C.y C.W _ _ hG (fun _ => rfl)).2⟩
  · obtain ⟨C, a, i₁, hQ, ha, hu⟩ := hm
    obtain ⟨A', x, -, hG⟩ := hLv A L B s hM S hS hpi C a i₁ hQ ha hu
    have hL := hUp A L S A' _ _ _ x C.Q C.y C.W _ i₁ hG ha
    exact ⟨_, _, _, _, _, _, _, _, _, hL, hCov A L B s hM S hS hpi A' _ _ _ x C.Q C.y C.W _ _ hG ha hL.1.2.2,
      fun h => absurd h hss⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
