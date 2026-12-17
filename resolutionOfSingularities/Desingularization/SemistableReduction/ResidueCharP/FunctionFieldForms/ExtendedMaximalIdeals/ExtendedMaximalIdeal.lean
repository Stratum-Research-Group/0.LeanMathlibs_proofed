import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {vk : Valuation kk ℝ≥0} {F : Type u} [Field F] [Algebra kk F]

theorem mul_mem_nonunitsIn_left (S : Subalgebra vk.integer F) {a b : F} (ha : a ∈ S) (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    a * b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
  refine ⟨S.mul_mem ha hb.1, fun ⟨_, h0, hi⟩ => hb.2 ⟨hb.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have : a * (a * b)⁻¹ = b⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [← this]; exact S.mul_mem ha hi

theorem one_notMem_nonunitsIn (S : Subalgebra vk.integer F) : (1 : F) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S :=
  fun h => h.2 ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem zero_mem_nonunitsIn_of_integer (S : Subalgebra vk.integer F) : (0 : F) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S :=
  ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem ne_zero_and_inv_mem_of_notMem_nonunitsIn (S : Subalgebra vk.integer F) {s : F} (hs : s ∈ S) (h : s ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    s ≠ 0 ∧ s⁻¹ ∈ S := by
  by_contra hc
  exact h ⟨hs, fun ⟨_, h0, hi⟩ => hc ⟨h0, hi⟩⟩

theorem sum_mem_nonunitsIn_of_add_mem (S : Subalgebra vk.integer F)
    (hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)
    {ι : Type*} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∑ i ∈ s, f i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S :=
  Finset.sum_induction f (· ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) (fun a b ha hb => hadd a ha b hb) (zero_mem_nonunitsIn_of_integer S) hf
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.inclusion_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {s : L.FormField} (hs : s ∈ S) :
    L.incl s ∈ L.baseChangeSubalgebra S :=
  Algebra.subset_adjoin ⟨s, hs, rfl⟩

theorem FunctionFieldForm.algebraMap_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {c : g.Eb} (hc : g.vE c ≤ 1) :
    algebraMap g.Eb K c ∈ L.baseChangeSubalgebra S :=
  (L.baseChangeSubalgebra S).algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem FunctionFieldForm.mem_nonunitsIn_of_valuation_lt_one (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (hO : L.integerImage ⊆ S)
    (hpi : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) {y : L.FormField} {x : g.Eb} (hx : x ∈ L.E) (hlt : g.vE x < 1)
    (hy : L.incl y = algebraMap g.Eb K x) : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
  obtain ⟨w, hw, hwle, rfl⟩ := L.unif x hx hlt
  obtain ⟨z, hz⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield w hw
  have hzS : z ∈ S := hO ⟨w, hw, hwle, hz⟩
  have : y = z * L.uniformizerForm := L.incl.injective (by rw [hy, map_mul, map_mul, L.inclusion_uniformizerForm, hz, mul_comm])
  rw [this]; exact mul_mem_nonunitsIn_left S hzS hpi

theorem FunctionFieldForm.exists_eq_sum_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (s : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1) ∧ (∀ i, s i ∈ S) ∧
      x = ∑ i, algebraMap g.Eb K (c i) * L.incl (s i) := by
  have hspan : x ∈ Submodule.span g.vE.integer (L.incl '' (S : Set L.FormField)) := by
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

theorem FunctionFieldForm.exists_eq_add_sum_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ s ∈ S, ∃ (n : ℕ) (c : Fin n → g.Eb) (t : Fin n → L.FormField), (∀ i, g.vE (c i) < 1) ∧ (∀ i, t i ∈ S) ∧
      x = L.incl s + ∑ i, algebraMap g.Eb K (c i) * L.incl (t i) := by
  obtain ⟨n, c, t, hc, ht, rfl⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S hx
  choose r hrE hr1 hr using fun i => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (c i) (hc i)
  have hr1' : ∀ i, g.vE (r i) ≤ 1 := fun i => by rcases hr1 i with h | h <;> simp [h]
  have hcm : ∀ i, L.incl (algebraMap L.valuation.integer L.FormField ⟨⟨r i, L.le (hrE i)⟩, hr1' i⟩) = algebraMap g.Eb K (r i) :=
    fun i => L.compat ⟨r i, L.le (hrE i)⟩
  refine ⟨∑ i, algebraMap L.valuation.integer L.FormField ⟨⟨r i, L.le (hrE i)⟩, hr1' i⟩ * t i,
    Subalgebra.sum_mem _ fun i _ => S.mul_mem (S.algebraMap_mem _) (ht i),
    n, fun i => c i - r i, t, hr, ht, ?_⟩
  simp only [map_sum, map_mul, hcm, map_sub, sub_mul, Finset.sum_sub_distrib]
  abel

theorem FunctionFieldForm.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {t : L.FormField} (ht : t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    (⟨L.incl t, L.inclusion_mem_baseChangeSubalgebra S ht.1⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaxIdeal S :=
  Ideal.subset_span (Or.inl ⟨t, ht, rfl⟩)

theorem FunctionFieldForm.algebraMap_mem_extendedMaxIdeal (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {c : g.Eb} (hc : g.vE c < 1) :
    (⟨algebraMap g.Eb K c, L.algebraMap_mem_baseChangeSubalgebra S hc.le⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaxIdeal S :=
  Ideal.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem FunctionFieldForm.exists_sub_mem_extendedMaxIdeal (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (x : L.baseChangeSubalgebra S) :
    ∃ (s : L.FormField) (hs : s ∈ S), x - ⟨L.incl s, L.inclusion_mem_baseChangeSubalgebra S hs⟩ ∈ L.extendedMaxIdeal S := by
  obtain ⟨s, hs, n, c, t, hc, ht, hx⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S x.2
  refine ⟨s, hs, ?_⟩
  have : x - ⟨L.incl s, L.inclusion_mem_baseChangeSubalgebra S hs⟩ = ∑ i, (⟨algebraMap g.Eb K (c i), L.algebraMap_mem_baseChangeSubalgebra S (hc i).le⟩ :
      L.baseChangeSubalgebra S) * ⟨L.incl (t i), L.inclusion_mem_baseChangeSubalgebra S (ht i)⟩ := by
    apply Subtype.ext
    push_cast
    rw [hx, add_sub_cancel_left]
  rw [this]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaxIdeal S (hc i))

theorem FunctionFieldForm.extendedMaxIdeal_isMaximal_of_one_notMem (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaxIdeal S) :
    (L.extendedMaxIdeal S).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨h1, fun J x hle hx hxJ => ?_⟩
  obtain ⟨s, hs, hd⟩ := L.exists_sub_mem_extendedMaxIdeal S x
  by_cases hsn : s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S
  · exact absurd (by simpa using (L.extendedMaxIdeal S).add_mem hd (L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn S hsn)) hx
  · obtain ⟨hs0, hsi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn S hs hsn
    have hxu : x * ⟨L.incl s⁻¹, L.inclusion_mem_baseChangeSubalgebra S hsi⟩ - (x - ⟨L.incl s, L.inclusion_mem_baseChangeSubalgebra S hs⟩) *
        ⟨L.incl s⁻¹, L.inclusion_mem_baseChangeSubalgebra S hsi⟩ = 1 := by
      apply Subtype.ext
      push_cast
      rw [sub_mul, sub_sub_cancel, ← map_mul, mul_inv_cancel₀ hs0, map_one]
    rw [← hxu]
    exact J.sub_mem (J.mul_mem_right _ hxJ) (hle (Ideal.mul_mem_right _ _ hd))
end

end Desingularization.SemistableReduction.LevelIdeals
