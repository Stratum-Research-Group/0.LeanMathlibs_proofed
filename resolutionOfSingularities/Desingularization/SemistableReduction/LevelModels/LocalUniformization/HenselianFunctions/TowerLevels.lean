import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem mem_henselization_of_mem (w : Valuation Ω ℝ≥0) (F : IntermediateField k Ω) {a : Ω} (ha : a ∈ F) : a ∈ henselization w F :=
  ⟨isSeparable_algebraMap (⟨a, ha⟩ : F), fun ε hε => ⟨a, ha, by simpa using hε⟩⟩

theorem isGround_normValuation_of_isLargeExtension (hB : IsLargeExtension k Ω) : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

theorem trdeg_adjoinParams_lt_of_trdeg_lt {K : IntermediateField k Ω} (h : Algebra.trdeg k K < Cardinal.aleph0) {N : ℕ} (a : Fin N → Ω) :
    Algebra.trdeg k (adjoinParams K a) < Cardinal.aleph0 :=
  (JacobianBound.trdeg_adjoinParams_le K a).trans_lt (Cardinal.add_lt_aleph0 h (Cardinal.natCast_lt_aleph0))

theorem trdeg_finite_of_isFull {K : IntermediateField k Ω} (h : IsFull (normValuation Ω) K) : Algebra.trdeg k K < Cardinal.aleph0 := by
  obtain ⟨C, -⟩ := h
  exact EventuallyOnCharts.trdeg_finite_of_chart C

theorem isRankOneValuedFunctionField_restrictValuation (hB : IsLargeExtension k Ω) {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {x : Ω} (hx : x ∈ K)
    (h0 : ‖x‖₊ ≠ 0) (h1 : ‖x‖₊ ≠ 1) : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K) :=
  ⟨hK, by
    have e : (restrictValuation (normValuation Ω) K).comap (algebraMap k K) = (normValuation Ω).comap (algebraMap k Ω) := Valuation.ext fun _ => rfl
    rw [e]; exact hB.ground,
   ⟨⟨x, hx⟩, h0, h1⟩⟩

theorem isAffineModel_adjoinParams_sup_adjoin (hB : IsLargeExtension k Ω) {K : IntermediateField k Ω} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hA : IsAffineModel (normValuation Ω) K A)
    {m : ℕ} (b : Fin m → Ω) (hb : ∀ i, ‖b i‖₊ ≤ 1) :
    IsAffineModel (normValuation Ω) (adjoinParams K b) (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b)) := by
  classical
  have h := hA.sup_adjoin (Finset.univ.image b) (by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hb i)
  have e : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by simp
  rw [e] at h
  exact h

def towerLevelOfComponents {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a) (grp : ∀ t, (FF t).HasGroupLaw) (tori : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (Ax : Fin m → FormalFlow (adjoinParams K₀ T)) (var : Fin m → Fin j) (fam : Fin m → Fin n) (par : Fin m → Fin N)
    (isAx : ∀ l, IsFlowFamily (Ax l) (T (var l)) (par l) (FF (fam l))) (var_norm : ∀ l, ‖T (var l)‖₊ = (Ax l).radius)
    (fix_vars : ∀ l, ∀ i ∈ Set.range var, ∀ f : adjoinParams K₀ T, (f : Ω) = T i → (Ax l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ Set.range var, (FF t).IsSemiInvariant (T i)) : FlowConfiguration K₀ j T N a n :=
  { family := FF, grp := grp, tori := tori, m := m, Ax := Ax, var := var, fam := fam, par := par, isAx := isAx,
    var_norm := var_norm, V := Set.range var, var_mem := fun l => ⟨l, rfl⟩, toPowerSeries_adjoinedVar_eq_C := fix_vars, semi := semi,
    markedTight := fun _ => False, isTightAt_radius_of_markedTight := fun _ h => h.elim }

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
