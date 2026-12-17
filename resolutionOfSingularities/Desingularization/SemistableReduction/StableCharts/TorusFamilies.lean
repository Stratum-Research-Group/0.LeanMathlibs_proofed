import Desingularization.SemistableReduction.StableCharts.GroupLawCast
import Desingularization.SemistableReduction.StableCharts.IsometricAlgEquivExtension
import Desingularization.LocalUniformization.ResolutionBasic
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem normValuation_algebraMap_eq_one (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
  rw [normValuation_apply]; ext; simpa using hB.triv c hc

theorem trdeg_adjoinTuple_lt_alephZero {K : IntermediateField k Ω} (h : Algebra.trdeg k K < Cardinal.aleph0) {N : ℕ} (a : Fin N → Ω) :
    Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0 :=
  (JacobianBound.trdeg_adjoinTuple_le K a).trans_lt (Cardinal.add_lt_aleph0 h (Cardinal.natCast_lt_aleph0))

theorem trdeg_lt_alephZero_of_isFullValuation {K : IntermediateField k Ω} (h : IsFullValuation (normValuation Ω) K) : Algebra.trdeg k K < Cardinal.aleph0 := by
  obtain ⟨C, -⟩ := h
  exact DominatingCharts.trdeg_finite_of_chart C

theorem isRankOneFunctionFieldValuation_restrict (hB : LargeField k Ω) {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {x : Ω} (hx : x ∈ K)
    (h0 : ‖x‖₊ ≠ 0) (h1 : ‖x‖₊ ≠ 1) : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K) :=
  ⟨hK, fun c hc => by
    show normValuation Ω (algebraMap K Ω (algebraMap k K c)) = 1
    rw [← IsScalarTower.algebraMap_apply]; exact normValuation_algebraMap_eq_one hB c hc,
   ⟨⟨x, hx⟩, h0, h1⟩⟩

theorem isAffineModel_adjoinTuple (hB : LargeField k Ω) {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel (normValuation Ω) K A)
    {m : ℕ} (b : Fin m → Ω) (hb : ∀ i, ‖b i‖₊ ≤ 1) :
    IsAffineModel (normValuation Ω) (adjoinTuple K b) (A ⊔ Algebra.adjoin k (Set.range b)) := by
  classical
  have h := hA.sup_adjoin (normValuation_algebraMap_eq_one hB) (Finset.univ.image b) (by
    intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact hb i)
  have e : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by simp
  rw [e] at h
  exact h

def ofTorusFamilies {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a) (grp : ∀ t, (FF t).IsGroupLaw) (tori : ∀ i, ∃ t, (FF t).IsTorus K₀ T i)
    (m : ℕ) (Ax : Fin m → FormalFlow (adjoinTuple K₀ T)) (var : Fin m → Fin j) (fam : Fin m → Fin n) (par : Fin m → Fin N)
    (isAx : ∀ l, IsFormalFlowFamily (Ax l) (T (var l)) (par l) (FF (fam l))) (var_norm : ∀ l, ‖T (var l)‖₊ = (Ax l).radius)
    (fix_vars : ∀ l, ∀ i ∈ Set.range var, ∀ f : adjoinTuple K₀ T, (f : Ω) = T i → (Ax l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ Set.range var, (FF t).MulByParameterField (T i)) : FormalFlowConfiguration K₀ j T N a n :=
  { family := FF, grp := grp, tori := tori, m := m, Ax := Ax, var := var, fam := fam, par := par, isAx := isAx,
    var_norm := var_norm, V := Set.range var, var_mem := fun l => ⟨l, rfl⟩, toPowerSeries_adjoinedVar := fix_vars, semi := semi,
    isPinned := fun _ => False, isTight_of_isPinned := fun _ h => h.elim }

end ChartCast
end Desingularization.SemistableReduction.FormalFlows
