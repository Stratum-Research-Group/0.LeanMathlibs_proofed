import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def FractionFieldEq {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    (A : Subalgebra vk.integer K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b

def NormalizationIsFG {k : Type u} [Field k] (vk : Valuation k ℝ≥0) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (A : Subalgebra vk.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG

def NormalizationIsFGPosChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE

def MemNormalizeIffIsIntegral : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K]
    (A : Subalgebra vk.integer K) (x : K), x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ↔ IsIntegral A x

def IsVertexValuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {K : Type u} [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K) (w : Valuation K ℝ≥0) : Prop :=
  (∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) ∧ (∀ a ∈ A, w a ≤ 1) ∧
    ∃ (n : ℕ) (W : Fin n → K), Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard g.Eb K n ∧ (∀ i, W i ∈ A) ∧ Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W

noncomputable def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.familyNormalizationOfLevelForm {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) : Subalgebra kk L.formField := Desingularization.LogRegularModels.normalization (L.comapSubalgebra A)

def ExistsEnlargementIntegralUpToUniformizer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
    ∃ A₁ : Subalgebra g.vE.integer K, A ≤ A₁ ∧ A₁.FG ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A₁ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ∧
      ∀ x : K, IsIntegral A₁ x → ∃ n : ℕ, algebraMap g.Eb K g.π ^ n * x ∈ A₁

def EventuallyUniformizerOfVertexValuation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A → ∀ w : Valuation K ℝ≥0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsVertexValuation g A w →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => ∀ x : L.formField, w (L.incl x) < 1 → w (L.incl x) ≤ g.vE L.ϖ

def VertexValuationsFinite : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A → {w : Valuation K ℝ≥0 | IsVertexValuation g A w}.Finite

def EventuallyDvdUniformizerOfVertexValuations : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => ∀ x ∈ L.familyNormalizationOfLevelForm A, (∀ w : Valuation K ℝ≥0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsVertexValuation g A w → w (L.incl x) ≤ g.vE L.ϖ) →
      ∃ y ∈ L.familyNormalizationOfLevelForm A, x = L.formUniformizer * y

def EventuallyLevelNormalizationFG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A ∧ ∃ t : Finset L.formField,
      L.familyNormalizationOfLevelForm A = Algebra.adjoin kk ((L.comapSubalgebra A : Set L.formField) ∪ (t : Set L.formField))

def EventuallyLevelFormIsLocalizationOfFG : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => ∃ A' : Subalgebra kk L.formField, A'.FG ∧ (∀ x : L.formField, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ x = a / b) ∧
      ∀ x : L.formField, x ∈ L.comapSubalgebra A ↔ ∃ a ∈ A', ∃ u ∈ A', u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u

def NormalizationFGOfReducedFiber : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A →
    (∀ x : K, IsIntegral A x → ∃ n : ℕ, algebraMap g.Eb K g.π ^ n * x ∈ A) →
    ∀ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A →
    (∃ t : Finset L.formField, L.familyNormalizationOfLevelForm A = Algebra.adjoin kk ((L.comapSubalgebra A : Set L.formField) ∪ (t : Set L.formField))) →
    (∀ x ∈ L.familyNormalizationOfLevelForm A, ∀ m : ℕ, 0 < m → (∃ y ∈ L.familyNormalizationOfLevelForm A, x ^ m = L.formUniformizer * y) → ∃ y ∈ L.familyNormalizationOfLevelForm A, x = L.formUniformizer * y) →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A = L.baseChangeSubalgebra (L.familyNormalizationOfLevelForm A) ∧ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG

def EssFiniteTypeOfFGFractionField : Prop :=
  ∀ (kk : Type u) [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A → Algebra.EssFiniteType g.Eb K

def VertexValuationLeOneOnLevelNormalization : Prop :=
  ∀ (kk : Type u) [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (w : Valuation K ℝ≥0), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsVertexValuation g A w →
    ∀ y ∈ L.familyNormalizationOfLevelForm A, w (L.incl y) ≤ 1

def PosCharLocalUniformizationImpliesEventuallyUniformizer : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyUniformizerOfVertexValuation.{u}

theorem ForAllLargeForms.and {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (hd : ∀ L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, ∃ L'' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L'' ∧ L' ≤ L'') {P Q : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K → Prop}
    (hP : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms P) (hQ : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms Q) : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L => P L ∧ Q L := by
  obtain ⟨L1, h1⟩ := hP
  obtain ⟨L2, h2⟩ := hQ
  obtain ⟨L3, h13, h23⟩ := hd L1 L2
  exact ⟨L3, fun L hL => ⟨h1 L (h13.trans hL), h2 L (h23.trans hL)⟩⟩

theorem ForAllLargeForms.forall_mem_of_finite {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (hn : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)) (hd : ∀ L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, ∃ L'' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L'' ∧ L' ≤ L'')
    {ι : Type*} {s : Set ι} (hs : s.Finite) {P : ι → Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K → Prop} (h : ∀ i ∈ s, Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms (P i)) :
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L => ∀ i ∈ s, P i L := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨hn.some, fun _ _ i hi => absurd hi (Set.notMem_empty i)⟩
  | @insert a s _ _ ih =>
    obtain ⟨L, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd (h a (Set.mem_insert a s)) (ih fun i hi => h i (Set.mem_insert_of_mem a hi))
    refine ⟨L, fun L' hL' i hi => ?_⟩
    rcases Set.mem_insert_iff.1 hi with rfl | hi
    · exact (hL L' hL').1
    · exact (hL L' hL').2 i hi

theorem normalizationIsFGPosChar_of_eventuallyUniformizer (hess : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeOfFGFractionField.{u}) (hex : _root_.Desingularization.SemistableReduction.LevelSubrings.ExistsForm.{u}) (hdir : _root_.Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsEnlargementIntegralUpToUniformizer.{u}) (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyUniformizerOfVertexValuation.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationsFinite.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.{u})
    (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelNormalizationFG.{u}) (h5 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationFGOfReducedFiber.{u}) (h6 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationLeOneOnLevelNormalization.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFGPosChar.{u} := by
  intro p _ kk _ _ _ g K _ _ A hA hF
  obtain ⟨A₁, hle, hA₁, hn, hgen⟩ := h0 p kk g K A hA hF
  have hF₁ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq A₁ := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hle ha, b, hle hb, hb0, rfl⟩
  have hne := hex kk g K (hess kk g K A₁ hA₁ hF₁)
  have hd := (hdir kk g K).1
  have e1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hne hd (h2 kk g K A₁ hA₁ hF₁) (fun w hw => h1 p kk g K A₁ hA₁ hF₁ w hw)
  obtain ⟨L, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd e1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd (h3 kk g K A₁ hA₁ hF₁) (h4 p kk g K A₁ hA₁ hF₁))
  obtain ⟨u1, u3, hc, ht⟩ := hL L le_rfl
  rw [← hn]
  refine (h5 kk g K A₁ hA₁ hF₁ hgen L hc ht ?_).2
  rintro x hx m hm ⟨y, hy, hxy⟩
  refine u3 x hx fun w hw => u1 w hw x ?_
  have hp : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec
  have hy1 := h6 kk g K A₁ L w hw y hy
  have h : w (L.incl x) ^ m = g.vE L.ϖ * w (L.incl y) := by
    rw [← map_pow, ← map_pow, hxy, map_mul, map_mul, hp, hw.1]
  by_contra hcon
  have h1' : 1 ≤ w (L.incl x) ^ m := one_le_pow₀ (not_lt.mp hcon)
  have h3' : g.vE L.ϖ * w (L.incl y) < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hy1) L.lt
  rw [h] at h1'
  exact absurd h1' (not_le.mpr h3')

theorem normalizationIsFGPosChar_of_localUniformization_of_vertexValuation (hR1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PosCharLocalUniformizationImpliesEventuallyUniformizer.{u}) (hess : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeOfFGFractionField.{u}) (hex : _root_.Desingularization.SemistableReduction.LevelSubrings.ExistsForm.{u}) (hdir : _root_.Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsEnlargementIntegralUpToUniformizer.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationsFinite.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.{u})
    (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelNormalizationFG.{u}) (h5 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationFGOfReducedFiber.{u}) (h6 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.VertexValuationLeOneOnLevelNormalization.{u}) : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFGPosChar.{u} :=
  fun hR => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizationIsFGPosChar_of_eventuallyUniformizer hess hex hdir h0 (hR1 hR) h2 h3 h4 h5 h6

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
