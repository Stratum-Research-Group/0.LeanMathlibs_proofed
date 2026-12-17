import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.AmbientField
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerSeriesModel
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

structure CoefficientField {kk : Type u} [Field kk] (g : RankOneBase kk) where
  s : kk →+* g.Eb
  le : ∀ c, g.vE (s c) ≤ 1
  sec : ∀ c, g.ρ ⟨s c, le c⟩ = c

structure IsHahnEmbedding {kk : Type u} [Field kk] (g : RankOneBase kk) (s : CoefficientField g) (κ : Type u) [Field κ] [Algebra kk κ] [Algebra g.Eb (RealHahnSeriesField κ)] : Prop where
  compat : ∀ c : g.Eb, ‖algebraMap g.Eb (RealHahnSeriesField κ) c‖ = ((g.vE c : ℝ≥0) : ℝ)
  const : ∀ c : kk, algebraMap g.Eb (RealHahnSeriesField κ) (s.s c) = RealHahnSeriesField.C (algebraMap kk κ c)
  coef : ∀ (c : g.Eb) (γ : ℝ), ∃ a : kk, (algebraMap g.Eb (RealHahnSeriesField κ) c).coeff γ = algebraMap kk κ a
  supp : ∀ (c : g.Eb) (γ : ℝ), (algebraMap g.Eb (RealHahnSeriesField κ) c).coeff γ ≠ 0 → ∃ q : ℚ, γ = (q : ℝ)

structure IsMixedCharHahnEmbedding {kk : Type u} [Field kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] (e : ℝ) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [Algebra kk κ]
    [TeichmullerExpansion.TeichmullerSeries.NormedFieldModel p e κ] [Algebra g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ)] : Prop where
  compat : ∀ c : g.Eb, ‖algebraMap g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ) c‖ = ((g.vE c : ℝ≥0) : ℝ)
  res : ∀ x : g.vE.integer, (algebraMap g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ) x).coeff 0 = algebraMap kk κ (g.ρ x)
  coef : ∀ (c : g.Eb) (γ : ℝ), ∃ a : kk, (algebraMap g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ) c).coeff γ = algebraMap kk κ a
  supp : ∀ (c : g.Eb) (γ : ℝ), (algebraMap g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ) c).coeff γ ≠ 0 → ∃ q : ℚ, γ = (q : ℝ)

abbrev AmbientStatement : Type (u + 1) :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] (_ : ℕ), Prop

def ForallMixedCharAmbientField (X : AmbientStatement.{u}) : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharZero g.Eb]
    (e : ℝ) (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ] [CharP κ p] [PerfectRing κ p] [TeichmullerExpansion.TeichmullerSeries.NormedFieldModel p e κ] [IsUltrametricDist (TeichmullerExpansion.TeichmullerSeries p e κ)]
    [Algebra g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ)], 0 < e → ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsMixedCharHahnEmbedding g p e κ → X kk g (TeichmullerExpansion.TeichmullerSeries p e κ) p

def ForallEqualCharAmbientField (X : AmbientStatement.{u}) : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharP g.Eb p] (s : CoefficientField g)
    (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ] [Algebra g.Eb (RealHahnSeriesField κ)],
    ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ → IsHahnEmbedding g s κ → X kk g (RealHahnSeriesField κ) p

def ForallAmbientField (X : AmbientStatement.{u}) : Prop := ForallMixedCharAmbientField X ∧ ForallEqualCharAmbientField X

def MixedCharAmbientFieldsExist : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharZero g.Eb],
    ∃ (e : ℝ) (κ : Type u) (_ : Field κ) (_ : Algebra kk κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (_ : PerfectRing κ p) (_ : TeichmullerExpansion.TeichmullerSeries.NormedFieldModel p e κ)
      (_ : IsUltrametricDist (TeichmullerExpansion.TeichmullerSeries p e κ)) (_ : Algebra g.Eb (TeichmullerExpansion.TeichmullerSeries p e κ)), 0 < e ∧ ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ ∧ IsMixedCharHahnEmbedding g p e κ

def EqualCharAmbientFieldsExist : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] [CharP g.Eb p],
    ∃ (s : CoefficientField g) (κ : Type u) (_ : Field κ) (_ : Algebra kk κ) (_ : IsAlgClosed κ) (_ : Algebra g.Eb (RealHahnSeriesField κ)),
      ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ ∧ IsHahnEmbedding g s κ

def AmbientFieldsExist : Prop := MixedCharAmbientFieldsExist.{u} ∧ EqualCharAmbientFieldsExist.{u}

theorem exists_ambientField_forall_statement (hEx : AmbientFieldsExist.{u}) (kk : Type u) [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] [CharP kk p] :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra g.Eb Ω), ∀ X : AmbientStatement.{u}, ForallAmbientField X → X kk g Ω p := by
  rcases g.charZero_or_charP p with h | h
  · obtain ⟨e, κ, _, _, _, _, _, _, _, _, he, hrk, hH⟩ := hEx.1 kk g p
    exact ⟨TeichmullerExpansion.TeichmullerSeries p e κ, inferInstance, inferInstance, inferInstance, fun X hX => hX.1 kk g p e κ he hrk hH⟩
  · obtain ⟨s, κ, _, _, _, _, hrk, hH⟩ := hEx.2 kk g p
    exact ⟨RealHahnSeriesField κ, inferInstance, inferInstance, inferInstance, fun X hX => hX.2 kk g p s κ hrk hH⟩

def AmbientFieldsSatisfyAxioms : Prop := ForallAmbientField.{u} fun _ _ g Ω _ _ _ _ => IsAmbientFieldOfGround g Ω

def EmbedsIntoAmbientFields : Prop := ForallAmbientField.{u} fun _ _ g Ω _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE Ω

end Desingularization.SemistableReduction.LevelIdeals
