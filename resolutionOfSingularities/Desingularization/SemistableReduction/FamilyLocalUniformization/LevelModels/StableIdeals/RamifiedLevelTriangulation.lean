import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.UnimodularSimplices.RationalConeSpan
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk]

noncomputable def stratum (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    Subalgebra g.vE.integer K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R (Ideal.span {x : R | (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K)})

def levelMonomials {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Set K :=
  {m | m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R ∧ m ∈ Set.range L.incl}

def HasLogCoordinatesAtLevel {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop :=
  ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R), (∀ a, (C.e a : K) ∈ Set.range L.incl) ∧ (∀ a, C.y a ∈ Set.range L.incl) ∧
    (∀ a, C.W a ∈ Set.range L.incl) ∧ ∀ s a, ((C.t s a : g.Eb)) ∈ L.E

def IsStrataComplex (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {h : ℕ} (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ)
    (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)) (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
    (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
    (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm ∧
  (∀ i, Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L₂ i) (V i) ∧ ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel (L₂ i) R) ∧
  (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → idx (cellAt i R) = i ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ∈ V i ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) ∧
    cellAt i (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) = cellAt i R) ∧
  (∀ i, ∀ R ∈ V i, ∀ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → (cellAt i R = cellAt i R' ↔ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R')) ∧
  (∀ j, ∃ R ∈ V (idx j), Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ cellAt (idx j) R = j) ∧
  (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R →
    (∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∀ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R),
      ev i (cellAt i R) (m * m') = ev i (cellAt i R) m + ev i (cellAt i R) m' ∧
      (ev i (cellAt i R) m = ev i (cellAt i R) m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (m / m'))) ∧
    (∀ φ : (Fin (r (cellAt i R)) → ℤ) →+ ℤ, ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∃ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R),
      φ = ev i (cellAt i R) m - ev i (cellAt i R) m') ∧
    (∀ φ : (Fin (r (cellAt i R)) → ℤ) →+ ℤ, (∀ w ∈ Vc (cellAt i R), 0 ≤ φ w) ↔
      ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ev i (cellAt i R) m = φ) ∧
    ℓ (cellAt i R) = ev i (cellAt i R) ((L₂ i).incl (L₂ i).formUniformizer)) ∧
  (∀ i j j', idx j = i → idx j' = i → (le j' j ↔ ∃ R ∈ V i, ∃ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧ cellAt i R = j ∧
    cellAt i R' = j' ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R')) ∧
  (∀ i, ∀ R ∈ V i, ∀ R' ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → le (cellAt i R') (cellAt i R) →
    ∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials (L₂ i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∀ w, ev i (cellAt i R) m (gm (cellAt i R') (cellAt i R) w) = ev i (cellAt i R') m w)

def IsUnimodularConcaveTriangulation (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)) (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ)
    (le : Fin n → Fin n → Prop) (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (c : ℕ)
    (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ) : Prop :=
  1 ≤ c ∧
  (∀ j, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation (Vc j) (ℓ j) c (T j)) ∧
  (∀ j, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlyConcaveOn (T j) (ω j)) ∧
  (∀ j i, le j i → ∀ s ∈ T j, s.image (gm j i) ∈ T i) ∧
  (∀ j i, le j i → ∀ t ∈ T i, (∀ v ∈ t, Desingularization.SemistableReduction.KnudsenMumfordWaterman.toRatVec v ∈ Desingularization.SemistableReduction.KnudsenMumfordWaterman.rationalCone ((Vc j).image (gm j i))) →
    ∃ s ∈ T j, s.image (gm j i) = t) ∧
  (∀ j i, le j i → ∀ s ∈ T j, ∀ v ∈ s, ω i (gm j i v) = ω j v) ∧
  (∀ j, ∀ s ∈ T j, (∀ t ∈ T j, s ⊆ t → t = s) → ∀ v ∈ Vc j, ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ Submodule.span ℤ (s : Set (Fin (r j) → ℤ)))

def IsRamifiedLevel {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (c : ℕ) (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) : Prop :=
  (∀ i, L₂ i ≤ L i) ∧ (∀ i, (L i).toDiscretelyValuedSubfield = L₀) ∧ L₀.ϖ ^ c = L₂₀.ϖ ∧
  L₀.E = L₂₀.E ⊔ IntermediateField.adjoin kk {L₀.ϖ} ∧
  ∀ i, ∀ x : K i, x ∈ Set.range (L i).incl ↔ ∃ (m : ℕ) (a : Fin m → g.Eb) (f : Fin m → K i),
    (∀ t, a t ∈ L₀.E) ∧ (∀ t, f t ∈ Set.range (L₂ i).incl) ∧ x = ∑ t, algebraMap g.Eb (K i) (a t) * f t

def IsTriangulationIdeal {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
    (c k : ℕ) (cellAt : Subalgebra g.vE.integer K → Fin n) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ))
    (𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  ∀ R ∈ V, (¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → 𝔨 R = (R : Set K)) ∧
    (Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → 𝔨 R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R ∧ ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T (cellAt R), ∀ w ∈ s, (c : ℤ) * (ω (cellAt R) w + k) ≤ ev (cellAt R) m w})

def ExistsRamifiedLevelAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)] (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i))
    (c : ℕ), (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → 1 ≤ c → ∃ (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L

def ExistsCoherentMonomialIdealAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)),
      (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L →
      ∃ (k : ℕ) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) ∧
        (∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) ∧
        ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) ∧
          (∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) (𝔨 i) R) ∧
          (∀ R ∈ V i, 𝔨 i R = (L i).spanImage R {m | (L i).incl m ∈ 𝔨 i R ∧ m ∈ Desingularization.LogRegularModels.monomials (L i).uniformizerIdeal ((L i).comapSubalgebra R)}) ∧
          Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (V i) ∧ Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn (L i) (V i) (𝔨 i)

def NormalizedBlowupSemistableAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE →
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (k : ℕ) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)),
      (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      (∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsTriangulationIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) →
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i))) →
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i)) ∧ Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i)) ∧
        ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver (L i) R ∧ Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (L i).formUniformizer ((L i).comapSubalgebra R)
end

def ExistsRamifiedLevel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsRamifiedLevelAt g

def ExistsCoherentMonomialIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentMonomialIdealAt g

def NormalizedBlowupSemistable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupSemistableAt g

theorem exists_isUnimodularConcaveTriangulation (hK : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
    (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (hC : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm) :
    ∃ (c : ℕ) (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω := by
  obtain ⟨c, T, ω, h1, h2, h3, h4, h5, h6⟩ := hK n r Vc ℓ le gm hC
  exact ⟨c, T, ω, h1, h2, h3, h4, h5, h6, fun j s hs hmax => Desingularization.SemistableReduction.RationalConeComplexes.exists_zsmul_mem_span_of_maximal_simplex (Vc j) (ℓ j) c (T j) (h2 j) s hs hmax⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
