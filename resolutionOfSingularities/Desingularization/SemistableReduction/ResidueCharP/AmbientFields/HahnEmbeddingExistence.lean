import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.AmbientFieldStatements
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

def CoefficientFieldExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharP g.Eb p], Nonempty (CoefficientField g)

def InfiniteTrdegAlgClosedExtensionExists : Prop :=
  ∀ (kk : Type u) [Field kk], ∃ (κ : Type u) (_ : Field κ) (_ : Algebra kk κ) (_ : IsAlgClosed κ),
    ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ

def HahnEmbeddingExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharP g.Eb p] (s : CoefficientField g)
    (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ], ∃ _ : Algebra g.Eb (RealHahnSeriesField κ), IsHahnEmbedding g s κ

def MixedCharHahnFieldExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℝ), 0 < e → ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p],
    ∃ _ : TeichmullerExpansion.TeichmullerSeries.NormedFieldModel p e κ, IsUltrametricDist (TeichmullerExpansion.TeichmullerSeries p e κ)

theorem mixedCharHahnField_exists_of_model_of_ultrametric (h1 : TeichmullerExpansion.TeichmullerSeries.ExistsNormedFieldStructure.{u}) (h2 : TeichmullerExpansion.TeichmullerSeries.IsUltrametricDistOfField.{u}) : MixedCharHahnFieldExists.{u} := by
  intro p _ e he κ _ _ _
  obtain ⟨m⟩ := h1 p e he κ
  exact ⟨m, h2 p e he κ⟩

def MixedCharHahnEmbeddingExists : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharZero g.Eb] (e : ℝ)
    (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ] [CharP κ p] [PerfectRing κ p] [TeichmullerExpansion.TeichmullerSeries.NormedFieldModel p e κ] [IsUltrametricDist (TeichmullerExpansion.TeichmullerSeries p e κ)],
    0 < e → ((g.vE (p : g.Eb) : ℝ≥0) : ℝ) = Real.exp (-e) → ∃ _ : Algebra g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ), IsMixedCharHahnEmbedding g p e κ

theorem equalCharAmbientFields_exist_of_hahnEmbedding (hC : CoefficientFieldExists.{u}) (hK : InfiniteTrdegAlgClosedExtensionExists.{u}) (hH : HahnEmbeddingExists.{u}) : EqualCharAmbientFieldsExist.{u} := by
  intro kk _ _ g p _ _ _
  obtain ⟨s⟩ := hC kk g p
  obtain ⟨κ, _, _, _, hrk⟩ := hK kk
  obtain ⟨_, h⟩ := hH kk g p s κ
  exact ⟨s, κ, inferInstance, inferInstance, inferInstance, inferInstance, hrk, h⟩

theorem mixedCharAmbientFields_exist_of_hahnEmbedding (hK : InfiniteTrdegAlgClosedExtensionExists.{u}) (hP : MixedCharHahnFieldExists.{u}) (hE : MixedCharHahnEmbeddingExists.{u}) : MixedCharAmbientFieldsExist.{u} := by
  intro kk _ _ g p _ _ _
  obtain ⟨κ, _, _, _, hrk⟩ := hK kk
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap kk κ).injective p
  have : ExpChar κ p := ExpChar.prime Fact.out
  have : PerfectRing κ p := inferInstance
  have hp0 : (p : g.Eb) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpos : 0 < ((g.vE (p : g.Eb) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hp0))
  have hlt : ((g.vE (p : g.Eb) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast g.valuation_natCast_lt_one_of_charP p
  have he : 0 < -Real.log ((g.vE (p : g.Eb) : ℝ≥0) : ℝ) := by
    have := Real.log_neg hpos hlt
    linarith
  obtain ⟨_, _⟩ := hP p _ he κ
  obtain ⟨_, h⟩ := hE kk g p _ κ he (by rw [neg_neg, Real.exp_log hpos])
  exact ⟨_, κ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, he, hrk, h⟩

theorem ambientFields_exist_of_hahnEmbeddings (hC : CoefficientFieldExists.{u}) (hK : InfiniteTrdegAlgClosedExtensionExists.{u}) (hH : HahnEmbeddingExists.{u}) (hP : MixedCharHahnFieldExists.{u}) (hE : MixedCharHahnEmbeddingExists.{u}) : AmbientFieldsExist.{u} :=
  ⟨mixedCharAmbientFields_exist_of_hahnEmbedding hK hP hE, equalCharAmbientFields_exist_of_hahnEmbedding hC hK hH⟩

end Desingularization.SemistableReduction.LevelIdeals
