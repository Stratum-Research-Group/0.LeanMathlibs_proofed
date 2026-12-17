import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LinearDisjointness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem mul_mem_nonUnits (S : Subalgebra kk F) {a b : F} (ha : a ∈ S) (hb : b ∈ Desingularization.LogRegularModels.nonUnits S) :
    a * b ∈ Desingularization.LogRegularModels.nonUnits S := by
  refine ⟨S.mul_mem ha hb.1, fun ⟨_, h0, hi⟩ => hb.2 ⟨hb.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have : a * (a * b)⁻¹ = b⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [← this]; exact S.mul_mem ha hi

theorem zero_mem_nonUnits_of_subalgebra (S : Subalgebra kk F) : (0 : F) ∈ Desingularization.LogRegularModels.nonUnits S :=
  ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem ne_zero_and_inv_mem_of_notMem_nonUnits (S : Subalgebra kk F) {s : F} (hs : s ∈ S) (h : s ∉ Desingularization.LogRegularModels.nonUnits S) :
    s ≠ 0 ∧ s⁻¹ ∈ S := by
  by_contra hc
  exact h ⟨hs, fun ⟨_, h0, hi⟩ => hc ⟨h0, hi⟩⟩

theorem sum_mem_nonUnits_of_add_mem (S : Subalgebra kk F)
    (hadd : ∀ a ∈ Desingularization.LogRegularModels.nonUnits S, ∀ b ∈ Desingularization.LogRegularModels.nonUnits S, a + b ∈ Desingularization.LogRegularModels.nonUnits S)
    {ι : Type*} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ∈ Desingularization.LogRegularModels.nonUnits S) :
    ∑ i ∈ s, f i ∈ Desingularization.LogRegularModels.nonUnits S :=
  Finset.sum_induction f (· ∈ Desingularization.LogRegularModels.nonUnits S) (fun a b ha hb => hadd a ha b hb) (zero_mem_nonUnits_of_subalgebra S) hf
end

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.embedding_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {s : L.formField} (hs : s ∈ S) :
    L.incl s ∈ L.baseChangeSubalgebra S :=
  Algebra.subset_adjoin ⟨s, hs, rfl⟩

theorem FunctionFieldForm.algebraMap_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {c : g.Eb} (hc : g.vE c ≤ 1) :
    algebraMap g.Eb K c ∈ L.baseChangeSubalgebra S :=
  (L.baseChangeSubalgebra S).algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem FunctionFieldForm.mem_nonUnits_of_valuation_lt_one (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) (hO : L.subfieldIntegers ⊆ S)
    (hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S) {y : L.formField} {x : g.Eb} (hx : x ∈ L.E) (hlt : g.vE x < 1)
    (hy : L.incl y = algebraMap g.Eb K x) : y ∈ Desingularization.LogRegularModels.nonUnits S := by
  obtain ⟨w, hw, hwle, rfl⟩ := L.unif x hx hlt
  obtain ⟨z, hz⟩ := L.base w hw
  have hzS : z ∈ S := hO ⟨w, hw, hwle, hz⟩
  have : y = z * L.formUniformizer := L.incl.injective (by rw [hy, map_mul, map_mul, L.embedding_formUniformizer_eq_uniformizer, hz, mul_comm])
  rw [this]; exact mul_mem_nonUnits S hzS hpi

theorem FunctionFieldForm.exists_eq_sum_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (s : Fin n → L.formField), (∀ i, g.vE (c i) ≤ 1) ∧ (∀ i, s i ∈ S) ∧
      x = ∑ i, algebraMap g.Eb K (c i) * L.incl (s i) := by
  have hspan : x ∈ Submodule.span g.vE.integer (L.incl '' (S : Set L.formField)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      have : algebraMap g.vE.integer K r = r • L.incl 1 := by rw [map_one, Algebra.smul_def, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, S.one_mem, rfl⟩)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨s * t, S.mul_mem hs ht, map_mul _ _ _⟩
  obtain ⟨n, f, h, rfl⟩ := Submodule.mem_span_set'.1 hspan
  refine ⟨n, fun i => (f i : g.Eb), fun i => (h i).2.choose, fun i => (f i).2,
    fun i => (h i).2.choose_spec.1, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, (h i).2.choose_spec.2]; rfl

theorem FunctionFieldForm.exists_eq_add_sum_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ s ∈ S, ∃ (n : ℕ) (c : Fin n → g.Eb) (t : Fin n → L.formField), (∀ i, g.vE (c i) < 1) ∧ (∀ i, t i ∈ S) ∧
      x = L.incl s + ∑ i, algebraMap g.Eb K (c i) * L.incl (t i) := by
  obtain ⟨n, c, t, hc, ht, rfl⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S hx
  choose r hr using fun i => g.res (c i) (hc i)
  refine ⟨∑ i, algebraMap kk L.formField (r i) * t i,
    Subalgebra.sum_mem _ fun i _ => S.mul_mem (S.algebraMap_mem _) (ht i),
    n, fun i => c i - algebraMap kk g.Eb (r i), t, hr, ht, ?_⟩
  simp only [map_sum, map_mul, L.compat, map_sub, sub_mul, Finset.sum_sub_distrib]
  abel

theorem FunctionFieldForm.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {t : L.formField} (ht : t ∈ Desingularization.LogRegularModels.nonUnits S) :
    (⟨L.incl t, L.embedding_mem_baseChangeSubalgebra S ht.1⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaximalIdeal S :=
  Ideal.subset_span (Or.inl ⟨t, ht, rfl⟩)

theorem FunctionFieldForm.algebraMap_mem_extendedMaximalIdeal (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {c : g.Eb} (hc : g.vE c < 1) :
    (⟨algebraMap g.Eb K c, L.algebraMap_mem_baseChangeSubalgebra S hc.le⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaximalIdeal S :=
  Ideal.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem FunctionFieldForm.exists_sub_mem_extendedMaximalIdeal (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) (x : L.baseChangeSubalgebra S) :
    ∃ (s : L.formField) (hs : s ∈ S), x - ⟨L.incl s, L.embedding_mem_baseChangeSubalgebra S hs⟩ ∈ L.extendedMaximalIdeal S := by
  obtain ⟨s, hs, n, c, t, hc, ht, hx⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S x.2
  refine ⟨s, hs, ?_⟩
  have : x - ⟨L.incl s, L.embedding_mem_baseChangeSubalgebra S hs⟩ = ∑ i, (⟨algebraMap g.Eb K (c i), L.algebraMap_mem_baseChangeSubalgebra S (hc i).le⟩ :
      L.baseChangeSubalgebra S) * ⟨L.incl (t i), L.embedding_mem_baseChangeSubalgebra S (ht i)⟩ := by
    apply Subtype.ext
    push_cast
    rw [hx, add_sub_cancel_left]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaximalIdeal S (hc i))

theorem FunctionFieldForm.extendedMaximalIdeal_isMaximal_of_one_notMem (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) (h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaximalIdeal S) :
    (L.extendedMaximalIdeal S).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨h1, fun J x hle hx hxJ => ?_⟩
  obtain ⟨s, hs, hd⟩ := L.exists_sub_mem_extendedMaximalIdeal S x
  by_cases hsn : s ∈ Desingularization.LogRegularModels.nonUnits S
  · exact absurd (by simpa using (L.extendedMaximalIdeal S).add_mem hd (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits S hsn)) hx
  · obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonUnits S hs hsn
    have hxu : x * ⟨L.incl s⁻¹, L.embedding_mem_baseChangeSubalgebra S hsi⟩ - (x - ⟨L.incl s, L.embedding_mem_baseChangeSubalgebra S hs⟩) *
        ⟨L.incl s⁻¹, L.embedding_mem_baseChangeSubalgebra S hsi⟩ = 1 := by
      apply Subtype.ext
      push_cast
      rw [sub_mul, sub_sub_cancel, ← map_mul, mul_inv_cancel₀ hs0, map_one]
    rw [← hxu]
    exact J.sub_mem (J.mul_mem_right _ hxJ) (hle (Ideal.mul_mem_right _ _ hd))
end

end Desingularization.SemistableReduction.LevelSubrings
