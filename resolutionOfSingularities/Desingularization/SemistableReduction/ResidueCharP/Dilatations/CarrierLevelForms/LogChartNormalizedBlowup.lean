import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralOverEtaleInclusion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb}

def MemSumDifferences (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (T : Finset (L.E × (Fin r → ℤ))) (q0 x : L.E × (Fin r → ℤ)) : Prop :=
  ∃ q' ∈ polytopeMonoid L t, ∃ n : L.E × (Fin r → ℤ) → ℕ, x.1 = q'.1 * ∏ q ∈ T, (q.1 / q0.1) ^ n q ∧ x.2 = q'.2 + ∑ q ∈ T, n q • (q.2 - q0.2)

def PolytopeCutDichotomy (L : DiscreteSubfieldOver g B) : Prop :=
  ∀ (r m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (T : Finset (L.E × (Fin r → ℤ))) (q0 : L.E × (Fin r → ℤ)), 0 < m → (∀ q ∈ T, q.1 ≠ 0) → q0.1 ≠ 0 →
    (∃ p : ℕ, 0 < p ∧ MemSumDifferences L t T q0 (L.subfieldUniformizer⁻¹ ^ p, 0)) ∨
    ∃ (m' : ℕ) (t' : Fin m' → Fin r → g.Ebˣ), 0 < m' ∧ polytopeMonoid L t ⊆ polytopeMonoid L t' ∧ (∀ q ∈ T, (q.1 / q0.1, q.2 - q0.2) ∈ polytopeMonoid L t') ∧
      ∀ x ∈ polytopeMonoid L t', ∃ N : ℕ, 0 < N ∧ MemSumDifferences L t T q0 (x.1 ^ N, N • x.2)
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def SaturationNormalEtale (L : FunctionFieldFormOver g B K) : Prop :=
  ∀ (A : Subalgebra L.valuation.integer L.FormField) (r s m m' : ℕ) (t : Fin m → Fin r → g.Ebˣ) (t' : Fin m' → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A t e z → 0 < m → 0 < m' → polytopeMonoid L.toDiscreteSubfieldOver t ⊆ polytopeMonoid L.toDiscreteSubfieldOver t' →
    IsNormal (HomogeneousComponents.adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')) ∧
      ∃ h : logChartAlgebra L t' e z ≤ HomogeneousComponents.adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t'), IsEtaleInclusion (logChartAlgebra L t' e z) (HomogeneousComponents.adjoinTerms A e (polytopeMonoid L.toDiscreteSubfieldOver t')) h

def MonomialIdealGeneratedByTermsNear (L : FunctionFieldFormOver g B K) : Prop :=
  ∀ (X' : ModelSpace L.valuation L.FormField) (J : IdealSheaf L.valuation L.FormField) (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField)
    (S : Subalgebra L.valuation.integer L.FormField), IsCoherentIdealSheaf X' J → IsLogChartWith L A' t e z → spec A' ⊆ X' → S ∈ spec A' → IsMonomialAt L J S →
    ∃ f ∈ A', IsUnitIn S f ∧ ∃ T : Finset (L.E × (Fin r → ℤ)), (∀ q ∈ T, q ∈ polytopeMonoid L.toDiscreteSubfieldOver t ∧ q.1 ≠ 0) ∧
      IsGeneratedOn (away A' f) J (monomialTerm e '' (T : Set (L.E × (Fin r → ℤ))))

def LogChartAway (L : FunctionFieldFormOver g B K) : Prop :=
  ∀ (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField) (f : L.FormField),
    IsLogChartWith L A' t e z → f ∈ A' → f ≠ 0 → IsLogChartWith L (away A' f) t e z

theorem mem_of_mem_span_of_subset_subalgebra {k F : Type u} [Field k] {vk : Valuation k NNReal} [Field F] [Algebra k F] {R : Subalgebra vk.integer F} {T : Set F} (hT : T ⊆ R)
    {x : F} (hx : x ∈ span R T) : x ∈ R := by
  refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => hT hy) R.zero_mem (fun _ _ _ _ => R.add_mem) (fun a y _ hy => ?_) hx
  exact R.mul_mem a.2 hy

theorem span_eq_span_singleton_of_isUnitIn_mem {k F : Type u} [Field k] {vk : Valuation k NNReal} [Field F] [Algebra k F] {R : Subalgebra vk.integer F} {T : Set F} (hT : T ⊆ R)
    {u : F} (hu : IsUnitIn R u) (huT : u ∈ span R T) : span R T = span R {u} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxR := mem_of_mem_span_of_subset_subalgebra hT hx
    refine Submodule.mem_span_singleton.2 ⟨⟨x * u⁻¹, R.mul_mem hxR hu.2.2⟩, ?_⟩
    show x * u⁻¹ * u = x
    rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 huT)

theorem le_normalization {k F : Type u} [Field k] {vk : Valuation k NNReal} [Field F] [Algebra k F] (C : Subalgebra vk.integer F) : C ≤ normalization C :=
  fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (R := C) (A := F) (x := ⟨x, hx⟩))

theorem monomialTerm_prod_pow {k F : Type u} [Field k] [Field F] [Algebra k F] {r : ℕ} (e : Fin r → Fˣ) {ι : Type*} (T : Finset ι) (f : ι → k × (Fin r → ℤ)) (n : ι → ℕ) :
    monomialTerm e (∏ q ∈ T, (f q).1 ^ n q, ∑ q ∈ T, n q • (f q).2) = ∏ q ∈ T, monomialTerm e (f q) ^ n q := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [monomialTerm]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ← ih, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_pow, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]

theorem exists_monomialTerm_eq_of_memSumDifferences (L : FunctionFieldFormOver g B K) {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ} (e : Fin r → L.FormFieldˣ) {T : Finset (L.E × (Fin r → ℤ))} {q0 x : L.E × (Fin r → ℤ)}
    (hx : MemSumDifferences L.toDiscreteSubfieldOver t T q0 x) : ∃ q' ∈ polytopeMonoid L.toDiscreteSubfieldOver t, ∃ n : L.E × (Fin r → ℤ) → ℕ, monomialTerm e x = monomialTerm e q' * ∏ q ∈ T, (monomialTerm e q / monomialTerm e q0) ^ n q := by
  obtain ⟨q', hq', n, h1, h2⟩ := hx
  refine ⟨q', hq', n, ?_⟩
  have h3 := monomialTerm_prod_pow e T (fun q => ((q.1 / q0.1, q.2 - q0.2) : L.E × (Fin r → ℤ))) n
  simp only [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div] at h3
  rw [← h3, ← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul, ← h1, ← h2]

end

end Desingularization.SemistableReduction.LevelIdeals
