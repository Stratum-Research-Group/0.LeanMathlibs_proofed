import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.UnimodularSimplices.RationalConeSpan
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsSemistableAtLevel {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (L.uniformizerIdeal S), ∀ q : g.Eb × (Fin C.r → ℤ),
    (∀ s, g.vE (q.1 * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ q.2 i) ≤ 1) ↔ g.vE q.1 ≤ 1 ∧ ∀ i, g.vE (q.1 * L.ϖ ^ q.2 i) ≤ 1

theorem isSemistableForm_of_isSemistableAtLevel {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {S : Subalgebra L.valuation.integer L.FormField}
    (h : IsSemistableAtLevel L S) : IsSemistableForm L S := by
  obtain ⟨C, hC⟩ := h
  have hz : ∀ (x : L.E) (n : ℤ), ((x ^ n : L.E) : g.Eb) = (x : g.Eb) ^ n := fun x n => map_zpow₀ L.E.subtype x n
  refine ⟨C, Or.inr fun q => ?_⟩
  have h1 := hC ((q.1 : g.Eb), q.2)
  have h2 : q ∈ C.monoid ↔ ∀ s, g.vE ((q.1 : g.Eb) * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ q.2 i) ≤ 1 := by
    show (∀ s, L.valuation (q.1 * ((∏ i, C.t s i ^ q.2 i : L.Eˣ) : L.E)) ≤ 1) ↔ _
    refine forall_congr' fun s => ?_
    have : (((q.1 * ((∏ i, C.t s i ^ q.2 i : L.Eˣ) : L.E) : L.E)) : g.Eb) = (q.1 : g.Eb) * ∏ i, (((C.t s i : L.Eˣ) : L.E) : g.Eb) ^ q.2 i := by
      simp [Units.coe_prod, Units.val_zpow_eq_zpow_val, hz]
    show g.vE (((q.1 * ((∏ i, C.t s i ^ q.2 i : L.Eˣ) : L.E) : L.E)) : g.Eb) ≤ 1 ↔ _
    rw [this]
  rw [h2, h1]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  show _ ↔ g.vE (((q.1 * L.subfieldUniformizer ^ q.2 i : L.E)) : g.Eb) ≤ 1
  have : (((q.1 * L.subfieldUniformizer ^ q.2 i : L.E)) : g.Eb) = (q.1 : g.Eb) * L.ϖ ^ q.2 i := by
    simp [DiscreteSubfieldOver.subfieldUniformizer, hz]
  rw [this]

section
variable {kk : Type u} [Field kk]

noncomputable def stratum (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K] (R : Subalgebra g.vE.integer K) :
    Subalgebra g.vE.integer K :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R (Ideal.span {x : R | (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x : K)})

def levelMonomials {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Set K :=
  {m | m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R ∧ m ∈ Set.range L.incl}

def HasLogCoordOfLevel {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Prop :=
  ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R), (∀ a, (C.e a : K) ∈ Set.range L.incl) ∧ (∀ a, C.y a ∈ Set.range L.incl) ∧
    (∀ a, C.W a ∈ Set.range L.incl) ∧ ∀ s a, ((C.t s a : g.Eb)) ∈ L.E

def IsStrataComplex (g : RankOneBase kk) {h : ℕ} (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ)
    (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)) (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
    (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
    (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm ∧
  (∀ i, IsCoveredByFormCharts (L₂ i) (V i) ∧ ∀ R ∈ V i, IsVertical g R → HasLogCoordOfLevel (L₂ i) R) ∧
  (∀ i, ∀ R ∈ V i, IsVertical g R → idx (cellAt i R) = i ∧ stratum g R ∈ V i ∧ IsVertical g (stratum g R) ∧
    cellAt i (stratum g R) = cellAt i R) ∧
  (∀ i, ∀ R ∈ V i, ∀ R' ∈ V i, IsVertical g R → IsVertical g R' → (cellAt i R = cellAt i R' ↔ stratum g R = stratum g R')) ∧
  (∀ j, ∃ R ∈ V (idx j), IsVertical g R ∧ cellAt (idx j) R = j) ∧
  (∀ i, ∀ R ∈ V i, IsVertical g R →
    (∀ m ∈ levelMonomials (L₂ i) (stratum g R), ∀ m' ∈ levelMonomials (L₂ i) (stratum g R),
      ev i (cellAt i R) (m * m') = ev i (cellAt i R) m + ev i (cellAt i R) m' ∧
      (ev i (cellAt i R) m = ev i (cellAt i R) m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R) (m / m'))) ∧
    (∀ φ : (Fin (r (cellAt i R)) → ℤ) →+ ℤ, ∃ m ∈ levelMonomials (L₂ i) (stratum g R), ∃ m' ∈ levelMonomials (L₂ i) (stratum g R),
      φ = ev i (cellAt i R) m - ev i (cellAt i R) m') ∧
    (∀ φ : (Fin (r (cellAt i R)) → ℤ) →+ ℤ, (∀ w ∈ Vc (cellAt i R), 0 ≤ φ w) ↔
      ∃ m ∈ levelMonomials (L₂ i) (stratum g R), ev i (cellAt i R) m = φ) ∧
    ℓ (cellAt i R) = ev i (cellAt i R) ((L₂ i).incl (L₂ i).uniformizerForm)) ∧
  (∀ i j j', idx j = i → idx j' = i → (le j' j ↔ ∃ R ∈ V i, ∃ R' ∈ V i, IsVertical g R ∧ IsVertical g R' ∧ cellAt i R = j ∧
    cellAt i R' = j' ∧ stratum g R ≤ stratum g R')) ∧
  (∀ i, ∀ R ∈ V i, ∀ R' ∈ V i, IsVertical g R → IsVertical g R' → le (cellAt i R') (cellAt i R) →
    ∀ m ∈ levelMonomials (L₂ i) (stratum g R), ∀ w, ev i (cellAt i R) m (gm (cellAt i R') (cellAt i R) w) = ev i (cellAt i R') m w)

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

def IsRamifiedLevel {g : RankOneBase kk} {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (c : ℕ) (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) : Prop :=
  (∀ i, L₂ i ≤ L i) ∧ (∀ i, (L i).toDiscreteSubfieldOver = L₀) ∧ L₀.ϖ ^ c = L₂₀.ϖ ∧
  L₀.E = L₂₀.E ⊔ Subfield.closure {L₀.ϖ} ∧
  ∀ i, ∀ x : K i, x ∈ Set.range (L i).incl ↔ ∃ (m : ℕ) (a : Fin m → g.Eb) (f : Fin m → K i),
    (∀ t, a t ∈ L₀.E) ∧ (∀ t, f t ∈ Set.range (L₂ i).incl) ∧ x = ∑ t, algebraMap g.Eb (K i) (a t) * f t

def IsConcaveFunctionIdeal {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (L₂ L : FunctionFieldForm g K)
    {n : ℕ} {r : Fin n → ℕ} (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
    (c k : ℕ) (cellAt : Subalgebra g.vE.integer K → Fin n) (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ))
    (𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  ∀ R ∈ V, (¬ IsVertical g R → 𝔨 R = (R : Set K)) ∧
    (IsVertical g R → 𝔨 R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ levelMonomials L R ∧ ∃ m ∈ levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T (cellAt R), ∀ w ∈ s, (c : ℤ) * (ω (cellAt R) w + k) ≤ ev (cellAt R) m w})

def RamifiedLevelExistsAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)] (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i))
    (c : ℕ), (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) → 1 ≤ c → ∃ (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)), IsRamifiedLevel L₂₀ L₂ c L₀ L

def ExistsConcaveFunctionIdealAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) →
    ∀ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)),
      (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) → IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      IsRamifiedLevel L₂₀ L₂ c L₀ L →
      ∃ (k : ℕ) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) ∧
        (∀ i, IsConcaveFunctionIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) ∧
        ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (groundConstantIdealOnBase g (K i)) ∧
          (∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (groundConstantIdealOnBase g (K i)) (𝔨 i) R) ∧
          (∀ R ∈ V i, 𝔨 i R = (L i).extendIdeal R {m | (L i).incl m ∈ 𝔨 i R ∧ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R)}) ∧
          IsCoveredByFormCharts (L i) (V i) ∧ IdealHasFormOnCharts (L i) (V i) (𝔨 i)

def ChartsSemistableAt (g : RankOneBase kk) : Prop :=
  Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) →
    ∀ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (k : ℕ) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)),
      (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) → IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      (∀ i, IsConcaveFunctionIdeal (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i) (𝔨 i)) →
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (groundConstantIdealOnBase g (K i))) →
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i)) ∧ IsCoveredByFormCharts (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i)) ∧
        ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), IsVertical g R → IsPointDefinedOverForm (L i) R ∧ IsSemistableAtLevel (L i) ((L i).restrictSubalgebra R)
end

theorem exists_isUnimodularConcaveTriangulation (hK : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
    (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
    (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)) (hC : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm) :
    ∃ (c : ℕ) (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ),
      IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω := by
  obtain ⟨c, T, ω, h1, h2, h3, h4, h5, h6⟩ := hK n r Vc ℓ le gm hC
  exact ⟨c, T, ω, h1, h2, h3, h4, h5, h6,
    fun j s hs hmax => Desingularization.SemistableReduction.RationalConeComplexes.exists_zsmul_mem_span_of_maximal_simplex (Vc j) (ℓ j) c (T j) (h2 j) s hs hmax⟩

section
variable {kk : Type u} [Field kk]

def StrataComplexExistsAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → (∃ i, ∃ R ∈ V i, IsVertical g R) → ∀ L₁ : ∀ i, FunctionFieldForm g (K i),
    ∃ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)),
      (∀ i, L₁ i ≤ L₂ i) ∧ (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) ∧ IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev

def RefineWithoutVerticalAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → (∀ i, ∀ R ∈ V i, ¬ IsVertical g R) → ∀ L₁ : ∀ i, FunctionFieldForm g (K i),
    ∃ (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ i, L₁ i ≤ L i) ∧
      (∀ i, (L i).toDiscreteSubfieldOver = L₀) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (groundConstantIdealOnBase g (K i)) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (groundConstantIdealOnBase g (K i)) (𝔨 i) R) ∧
      (∀ i, ∀ R ∈ V i, 𝔨 i R = (L i).extendIdeal R {m | (L i).incl m ∈ 𝔨 i R ∧ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R)}) ∧
      (∀ i, IsCoveredByFormCharts (L i) (V i) ∧ IdealHasFormOnCharts (L i) (V i) (𝔨 i) ∧ IsCoveredByFormCharts (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      ∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), IsVertical g R → IsPointDefinedOverForm (L i) R ∧ IsSemistableAtLevel (L i) ((L i).restrictSubalgebra R)
end

end Desingularization.SemistableReduction.LevelIdeals
