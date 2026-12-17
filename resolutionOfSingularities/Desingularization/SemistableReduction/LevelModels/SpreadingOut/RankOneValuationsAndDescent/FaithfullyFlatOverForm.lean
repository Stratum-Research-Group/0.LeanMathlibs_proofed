import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegralCombination
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {I' : Set L.formField}

theorem FunctionFieldForm.baseChangeLocalization_eq_of_eq_top (h : L.extendedMaximalIdeal S = ⊤) : L.baseChangeLocalization S = L.baseChangeSubalgebra S := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun x hx => L.mem_baseChangeLocalization_of_mem S hx
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · exact absurd (by rw [h]; exact Submodule.mem_top) hb

theorem FunctionFieldForm.exists_mul_isIntegralCombination_of_mem_span (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hmax : (L.extendedMaximalIdeal S).IsMaximal) {z : K}
    (hz : z ∈ Submodule.span (L.baseChangeLocalization S) (L.incl '' I')) :
    ∃ b : L.baseChangeSubalgebra S, b ∉ L.extendedMaximalIdeal S ∧ L.IsIntegralCombination I' (z * b) := by
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S := (Ideal.ne_top_iff_one _).1 hmax.ne_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨1, h1, ?_⟩
    simp only [OneMemClass.coe_one, mul_one]
    exact ⟨1, fun _ => 1, fun _ => i, fun _ => by simp, fun _ => hi, by simp⟩
  | zero => exact ⟨1, h1, by rw [zero_mul]; exact L.isIntegralCombination_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨b', hb', h'⟩ := hy
    refine ⟨b * b', fun hm => (hmax.isPrime.mem_or_mem hm).elim hb hb', ?_⟩
    have e : (x + y) * ((b * b' : L.baseChangeSubalgebra S) : K) = (b' : K) * (x * b) + (b : K) * (y * b') := by
      push_cast; ring
    rw [e]
    exact L.isIntegralCombination_add (L.isIntegralCombination_mul S hImul h b'.2) (L.isIntegralCombination_mul S hImul h' b.2)
  | smul r x _ hx =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨a'', b'', hb'', h''⟩ :=
      exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime (show (r : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaximalIdeal S) from r.2)
    refine ⟨b * b'', fun hm => (hmax.isPrime.mem_or_mem hm).elim hb hb'', ?_⟩
    have e : (r • x) * ((b * b'' : L.baseChangeSubalgebra S) : K) = (a'' : K) * (x * b) := by
      rw [Subalgebra.smul_def, ← h'']; push_cast; ring
    rw [e]
    exact L.isIntegralCombination_mul S hImul h a''.2

theorem FunctionFieldForm.mem_of_embedding_mem_span_baseChangeLocalization (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) (hO : L.subfieldIntegers ⊆ S)
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hI0 : (0 : L.formField) ∈ I')
    (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I') (hmax : (L.extendedMaximalIdeal S).IsMaximal) {y : L.formField}
    (hy : L.incl y ∈ Submodule.span (L.baseChangeLocalization S) (L.incl '' I')) : y ∈ I' := by
  obtain ⟨b, hb, h⟩ := L.exists_mul_isIntegralCombination_of_mem_span S hImul hmax hy
  obtain ⟨m, e, β, he0, hele, hβS, hyβ, hbB⟩ := L.exists_coeffs_mul_mem_of_isIntegralCombination_mul S hS hL hO hImul hI0 hIadd b.2 h
  choose r hr using fun j => g.res (e j) (hele j)
  have hβ'S : (∑ j, algebraMap kk L.formField (r j) * β j) ∈ S :=
    Subalgebra.sum_mem _ fun j _ => S.mul_mem (S.algebraMap_mem _) (hβS j)
  have hdiff : b - ⟨L.incl (∑ j, algebraMap kk L.formField (r j) * β j), L.embedding_mem_baseChangeSubalgebra S hβ'S⟩ =
      ∑ j, (⟨algebraMap g.Eb K (e j - algebraMap kk g.Eb (r j)), L.algebraMap_mem_baseChangeSubalgebra S (hr j).le⟩ : L.baseChangeSubalgebra S) *
        ⟨L.incl (β j), L.embedding_mem_baseChangeSubalgebra S (hβS j)⟩ := by
    apply Subtype.ext
    push_cast
    rw [hbB]
    simp only [map_sum, map_mul, L.compat, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hdn : b - ⟨L.incl (∑ j, algebraMap kk L.formField (r j) * β j), L.embedding_mem_baseChangeSubalgebra S hβ'S⟩ ∈ L.extendedMaximalIdeal S := by
    rw [hdiff]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaximalIdeal S (hr j))
  have hβU : (∑ j, algebraMap kk L.formField (r j) * β j) ∉ Desingularization.LogRegularModels.nonUnits S := fun hn =>
    hb (by simpa using (L.extendedMaximalIdeal S).add_mem hdn (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits S hn))
  obtain ⟨hβ0, hβi⟩ := ne_zero_and_inv_mem_of_notMem_nonUnits S hβ'S hβU
  have hyβ' : y * (∑ j, algebraMap kk L.formField (r j) * β j) ∈ I' := by
    rw [Finset.mul_sum]
    refine Finset.sum_induction _ (· ∈ I') (fun a b ha hb => hIadd a ha b hb) hI0 fun j _ => ?_
    rw [mul_left_comm]
    exact hImul _ (S.algebraMap_mem _) _ (hyβ j)
  have hyeq : y = (∑ j, algebraMap kk L.formField (r j) * β j)⁻¹ * (y * (∑ j, algebraMap kk L.formField (r j) * β j)) := by
    rw [mul_left_comm, inv_mul_cancel₀ hβ0, mul_one]
  rw [hyeq]
  exact hImul _ hβi _ hyβ'
end

theorem faithfullyFlatOverForm_of_linearDisjointSymm (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) : FaithfullyFlatOverForm.{u} := by
  intro kk _ g K _ _ L R hR I' hI
  have hImul : ∀ s ∈ L.comapSubalgebra R, ∀ i ∈ I', s * i ∈ I' := fun s hs i hi => by
    rw [← hI]; exact Submodule.smul_mem _ (⟨s, hs⟩ : L.comapSubalgebra R) (Submodule.subset_span hi)
  have hI0 : (0 : L.formField) ∈ I' := by rw [← hI]; exact Submodule.zero_mem _
  have hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I' := fun i hi j hj => by
    rw [← hI]; exact Submodule.add_mem _ (Submodule.subset_span hi) (Submodule.subset_span hj)
  have hO : L.subfieldIntegers ⊆ L.comapSubalgebra R := by
    rintro y ⟨x, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x, hle⟩ : g.vE.integer)
  ext y
  constructor
  · intro hy
    have hy' : L.incl y ∈ Submodule.span R (L.incl '' I') := hy
    rcases hR with hC | ⟨_, hP⟩
    · rw [hC] at hy'
      exact L.mem_of_embedding_mem_span_baseChangeSubalgebra _ hS hL hO hImul hI0 hIadd hy'
    · rw [hP] at hy'
      by_cases htop : L.extendedMaximalIdeal (L.comapSubalgebra R) = ⊤
      · rw [L.baseChangeLocalization_eq_of_eq_top _ htop] at hy'
        exact L.mem_of_embedding_mem_span_baseChangeSubalgebra _ hS hL hO hImul hI0 hIadd hy'
      · exact L.mem_of_embedding_mem_span_baseChangeLocalization _ hS hL hO hImul hI0 hIadd
          (L.extendedMaximalIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)) hy'
  · intro hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩

end Desingularization.SemistableReduction.LevelSubrings
