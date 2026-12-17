import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

abbrev HasFractionField {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    (A : Subalgebra vk.integer K) : Prop := Desingularization.SemistableReduction.LevelSubrings.FractionFieldEq A

abbrev VertexValuationFinitenessAt {k : Type u} [Field k] (vk : Valuation k ℝ≥0) : Prop := Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk

def IsVertexValuation {kk : Type u} [Field kk] (g : RankOneBase kk) {K : Type u} [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K) (w : Valuation K ℝ≥0) : Prop :=
  (∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) ∧ (∀ a ∈ A, w a ≤ 1) ∧
    ∃ (n : ℕ) (W : Fin n → K), Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard g.Eb K n ∧ (∀ i, W i ∈ A) ∧ Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W

def EssFiniteTypeOfFG : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (A : Subalgebra g.vE.integer K), A.FG → HasFractionField A → Algebra.EssFiniteType g.Eb K

theorem EventuallyLarge.and {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (hd : ∀ L L' : FunctionFieldFormOver g B K, ∃ L'' : FunctionFieldFormOver g B K, L ≤ L'' ∧ L' ≤ L'') {P Q : FunctionFieldFormOver g B K → Prop}
    (hP : EventuallyLarge P) (hQ : EventuallyLarge Q) : EventuallyLarge fun L => P L ∧ Q L := by
  obtain ⟨L1, h1⟩ := hP
  obtain ⟨L2, h2⟩ := hQ
  obtain ⟨L3, h13, h23⟩ := hd L1 L2
  exact ⟨L3, fun L hL => ⟨h1 L (h13.trans hL), h2 L (h23.trans hL)⟩⟩

theorem EventuallyLarge.forall_of_finite {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (hn : Nonempty (FunctionFieldFormOver g B K)) (hd : ∀ L L' : FunctionFieldFormOver g B K, ∃ L'' : FunctionFieldFormOver g B K, L ≤ L'' ∧ L' ≤ L'')
    {ι : Type*} {s : Set ι} (hs : s.Finite) {P : ι → FunctionFieldFormOver g B K → Prop} (h : ∀ i ∈ s, EventuallyLarge (P i)) :
    EventuallyLarge fun L => ∀ i ∈ s, P i L := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨hn.some, fun _ _ i hi => absurd hi (Set.notMem_empty i)⟩
  | @insert a s _ _ ih =>
    obtain ⟨L, hL⟩ := EventuallyLarge.and hd (h a (Set.mem_insert a s)) (ih fun i hi => h i (Set.mem_insert_of_mem a hi))
    refine ⟨L, fun L' hL' i hi => ?_⟩
    rcases Set.mem_insert_iff.1 hi with rfl | hi
    · exact (hL L' hL').1
    · exact (hL L' hL').2 i hi

end Desingularization.SemistableReduction.LevelIdeals
