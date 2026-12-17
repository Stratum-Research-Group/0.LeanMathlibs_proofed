import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
import Desingularization.SemistableReduction.StableCharts.TorusInvariantMonomialization
import Desingularization.SemistableReduction.StableCharts.GaussTupleHeadTailRadii
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.CubeTranslations

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

namespace GaussVariableExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem prod_pow_mapDomain {M N : ℕ} (e : Fin M → Fin N) (he : Function.Injective e) (r : Fin N → ℝ≥0)
    (d : Fin M →₀ ℕ) : ∏ i, r i ^ (d.mapDomain e) i = ∏ i, r (e i) ^ d i := by
  classical
  rw [← Finsupp.prod_fintype (d.mapDomain e) (fun i n => r i ^ n) (fun _ => pow_zero _),
    ← Finsupp.prod_fintype d (fun i n => r (e i) ^ n) (fun _ => pow_zero _),
    Finsupp.prod_mapDomain_index_inj he]

theorem isGaussTuple_comp_of_injective {M N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} (hG : IsGaussTuple w K.val a r)
    (e : Fin M → Fin N) (he : Function.Injective e) : IsGaussTuple w K.val (a ∘ e) (r ∘ e) := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain _ he, MvPolynomial.eval₂_rename, prod_pow_mapDomain e he] at h
  exact h

def consIndices {j m : ℕ} (hm : m < j) : Fin (m + 1) → Fin j :=
  Fin.cons ⟨m, hm⟩ fun i => ⟨i, by omega⟩

theorem consIndices_injective {j m : ℕ} (hm : m < j) : Function.Injective (consIndices hm) := by
  refine Fin.cons_injective_iff.2 ⟨?_, fun x y h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp only at this
  have := i.2
  omega

theorem range_tail_comp_consIndices {j m : ℕ} (hm : m < j) (T : Fin j → Ω) :
    Set.range (Fin.tail (T ∘ consIndices hm)) = T '' {i | (i : ℕ) < m} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, by omega⟩, i.2, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem isGaussVariable_adjoinInitial {j : ℕ} {T : Fin j → Ω} {r : Fin j → ℝ≥0} (hG : IsGaussTuple w K.val T r) (hr : ∀ i, r i ≠ 0)
    (m : ℕ) (hm : m < j) : IsGaussVariable w (TorusInvariantField.adjoinInitial K T m) (T ⟨m, hm⟩) := by
  have h := MonomialChartAdjoinGauss.isGaussVariable_head_of_ne_zero (isGaussTuple_comp_of_injective hG (consIndices hm) (consIndices_injective hm)) (hr _)
  rw [range_tail_comp_consIndices hm T] at h
  exact h

end GaussVariableExtension

open Desingularization.SemistableReduction.CubeTranslations.GaussVariableExtension in
theorem localUniformizationGaussExtension_of_perfectBaseField (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : LocalUniformizationGaussExtension k := by
  intro Ω _ _ _ _ K₀ j T hk hEssFiniteType _ hT0 hG hE
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => Subtype.ext (hk c hc)
  exact TorusInvariantField.hasLocalMonomialization_sup_adjoin_of_isGaussVariable hw hEssFiniteType T (isGaussVariable_adjoinInitial hG (fun i => nnnorm_ne_zero_iff.2 (hT0 i))) hE

end Desingularization.SemistableReduction.CubeTranslations
