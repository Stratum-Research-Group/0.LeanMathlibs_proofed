import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSplitByMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussTupleReindex
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem prod_pow_mapDomain_of_injective {M N : ℕ} (e : Fin M → Fin N) (he : Function.Injective e) (r : Fin N → ℝ≥0)
    (d : Fin M →₀ ℕ) : ∏ i, r i ^ (d.mapDomain e) i = ∏ i, r (e i) ^ d i := by
  classical
  rw [← Finsupp.prod_fintype (d.mapDomain e) (fun i n => r i ^ n) (fun _ => pow_zero _),
    ← Finsupp.prod_fintype d (fun i n => r (e i) ^ n) (fun _ => pow_zero _),
    Finsupp.prod_mapDomain_index_inj he]

theorem isGaussTuple_comp_of_injective {M N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} (hG : IsGaussTuple w K.val a r)
    (e : Fin M → Fin N) (he : Function.Injective e) : IsGaussTuple w K.val (a ∘ e) (r ∘ e) := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain _ he, MvPolynomial.eval₂_rename, prod_pow_mapDomain_of_injective e he] at h
  exact h

def consIndex {j m : ℕ} (hm : m < j) : Fin (m + 1) → Fin j :=
  Fin.cons ⟨m, hm⟩ fun i => ⟨i, by omega⟩

theorem consIndex_injective {j m : ℕ} (hm : m < j) : Function.Injective (consIndex hm) := by
  refine Fin.cons_injective_iff.2 ⟨?_, fun x y h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp only at this
  have := i.2; omega

theorem range_tail_comp_consIndex {j m : ℕ} (hm : m < j) (T : Fin j → Ω) :
    Set.range (Fin.tail (T ∘ consIndex hm)) = T '' {i | (i : ℕ) < m} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, by omega⟩, i.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem isGaussVariable_adjoinFirstVariables {j : ℕ} {T : Fin j → Ω} {r : Fin j → ℝ≥0} (hG : IsGaussTuple w K.val T r) (hr : ∀ i, r i ≠ 0)
    (m : ℕ) (hm : m < j) : IsGaussVariable w (InvariantField.adjoinFirstVariables K T m) (T ⟨m, hm⟩) := by
  have h := MonomialChartOfGaussTuple.isGaussVariable_head_of_ne_zero (isGaussTuple_comp_of_injective hG (consIndex hm) (consIndex_injective hm)) (hr _)
  rw [range_tail_comp_consIndex hm T] at h
  exact h

end GaussTupleReindex

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleReindex in
theorem hasMonomialLocalUniformization_adjoinParams {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω))) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω))
    (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (hEssFiniteType : Algebra.EssFiniteType k K₀) (hT0 : ∀ i, T i ≠ 0)
    (hG : IsGaussTuple (normValuation Ω) K₀.val T (fun i => ‖T i‖₊)) (hE : HasMonomialLocalUniformization (normValuation Ω) K₀) : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T) :=
  InvariantField.hasMonomialLocalUniformization_sup_adjoin_of_isGaussVariable hg hDiv hEssFiniteType T (isGaussVariable_adjoinFirstVariables hG (fun i => nnnorm_ne_zero_iff.2 (hT0 i))) hE

theorem chartPropertyPassesToGaussExtension (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : (ChartPropertyPassesToGaussExtension (k := k)) := by
  intro Ω _ _ _ _ K₀ j T hk hDiv hEssFiniteType _ hT0 hG hE
  exact hasMonomialLocalUniformization_adjoinParams hk hDiv K₀ T hEssFiniteType hT0 hG hE

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
