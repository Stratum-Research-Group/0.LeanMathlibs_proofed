import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegralRepresentation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {I' : Set L.FormField}

theorem FunctionFieldForm.baseChangePoint_eq_of_extendedMaxIdeal_eq_top (h : L.extendedMaxIdeal S = ⊤) : L.baseChangePoint S = L.baseChangeSubalgebra S := by
  refine le_antisymm (Algebra.adjoin_le ?_) fun x hx => L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S hx
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hx
  · exact absurd (by rw [h]; exact Submodule.mem_top) hb

theorem FunctionFieldForm.exists_not_mem_extendedMaxIdeal_hasIntegralRepresentation_mul (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hmax : (L.extendedMaxIdeal S).IsMaximal) {z : K}
    (hz : z ∈ Submodule.span (L.baseChangePoint S) (L.incl '' I')) :
    ∃ b : L.baseChangeSubalgebra S, b ∉ L.extendedMaxIdeal S ∧ L.HasIntegralRepresentation I' (z * b) := by
  have h1 : (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaxIdeal S := (Ideal.ne_top_iff_one _).1 hmax.ne_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨1, h1, ?_⟩
    simp only [OneMemClass.coe_one, mul_one]
    exact ⟨1, fun _ => 1, fun _ => i, fun _ => by simp, fun _ => hi, by simp⟩
  | zero => exact ⟨1, h1, by rw [zero_mul]; exact L.hasIntegralRepresentation_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨b', hb', h'⟩ := hy
    refine ⟨b * b', fun hm => (hmax.isPrime.mem_or_mem hm).elim hb hb', ?_⟩
    have : (x + y) * ((b * b' : L.baseChangeSubalgebra S) : K) = (b' : K) * (x * b) + (b : K) * (y * b') := by
      push_cast; ring
    rw [this]
    exact L.hasIntegralRepresentation_add (L.hasIntegralRepresentation_mul S hImul h b'.2) (L.hasIntegralRepresentation_mul S hImul h' b.2)
  | smul r x _ hx =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨a'', b'', hb'', h''⟩ :=
      exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime (show (r : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.baseChangeSubalgebra S) (L.extendedMaxIdeal S) from r.2)
    refine ⟨b * b'', fun hm => (hmax.isPrime.mem_or_mem hm).elim hb hb'', ?_⟩
    have : (r • x) * ((b * b'' : L.baseChangeSubalgebra S) : K) = (a'' : K) * (x * b) := by
      rw [Subalgebra.smul_def, ← h'']; push_cast; ring
    rw [this]
    exact L.hasIntegralRepresentation_mul S hImul h a''.2

theorem FunctionFieldForm.mem_of_inclusion_mem_span_baseChangePoint (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (hO : L.integerImage ⊆ S)
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hI0 : (0 : L.FormField) ∈ I')
    (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I') (hmax : (L.extendedMaxIdeal S).IsMaximal) {y : L.FormField}
    (hy : L.incl y ∈ Submodule.span (L.baseChangePoint S) (L.incl '' I')) : y ∈ I' := by
  obtain ⟨b, hb, h⟩ := L.exists_not_mem_extendedMaxIdeal_hasIntegralRepresentation_mul S hImul hmax hy
  obtain ⟨m, e, β, he0, hele, hβS, hyβ, hbB⟩ := L.exists_coordinates_mul_mem_of_hasIntegralRepresentation S hS hL hO hImul hI0 hIadd b.2 h
  choose r hrE hr1 hr using fun j => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (e j) (hele j)
  have hr1' : ∀ j, g.vE (r j) ≤ 1 := fun j => by rcases hr1 j with h | h <;> simp [h]
  let ρ' : Fin (m + 1) → L.FormField := fun j => algebraMap L.E L.FormField ⟨r j, L.le (hrE j)⟩
  have hρS : ∀ j, ρ' j ∈ S := fun j => S.algebraMap_mem (⟨⟨r j, L.le (hrE j)⟩, hr1' j⟩ : L.valuation.integer)
  have hρi : ∀ j, L.incl (ρ' j) = algebraMap g.Eb K (r j) := fun j => L.compat ⟨r j, L.le (hrE j)⟩
  have hβ'S : (∑ j, ρ' j * β j) ∈ S :=
    Subalgebra.sum_mem _ fun j _ => S.mul_mem (hρS j) (hβS j)
  have hdiff : b - ⟨L.incl (∑ j, ρ' j * β j), L.inclusion_mem_baseChangeSubalgebra S hβ'S⟩ =
      ∑ j, (⟨algebraMap g.Eb K (e j - r j), L.algebraMap_mem_baseChangeSubalgebra S (hr j).le⟩ : L.baseChangeSubalgebra S) *
        ⟨L.incl (β j), L.inclusion_mem_baseChangeSubalgebra S (hβS j)⟩ := by
    apply Subtype.ext
    push_cast
    rw [hbB]
    simp only [map_sum, map_mul, hρi, map_sub, sub_mul, Finset.sum_sub_distrib]
  have hdn : b - ⟨L.incl (∑ j, ρ' j * β j), L.inclusion_mem_baseChangeSubalgebra S hβ'S⟩ ∈ L.extendedMaxIdeal S := by
    rw [hdiff]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaxIdeal S (hr j))
  have hβU : (∑ j, ρ' j * β j) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun hn =>
    hb (by simpa using (L.extendedMaxIdeal S).add_mem hdn (L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn S hn))
  obtain ⟨hβ0, hβi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn S hβ'S hβU
  have hyβ' : y * (∑ j, ρ' j * β j) ∈ I' := by
    rw [Finset.mul_sum]
    refine Finset.sum_induction _ (· ∈ I') (fun a b ha hb => hIadd a ha b hb) hI0 fun j _ => ?_
    rw [mul_left_comm]
    exact hImul _ (hρS j) _ (hyβ j)
  have : y = (∑ j, ρ' j * β j)⁻¹ * (y * (∑ j, ρ' j * β j)) := by
    rw [mul_left_comm, inv_mul_cancel₀ hβ0, mul_one]
  rw [this]
  exact hImul _ hβi _ hyβ'
end

theorem formOfExtendedSubmoduleEq_of_integersSplit (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : FormOfExtendedSubmoduleEq.{u} := by
  intro kk _ g K _ _ L R hR I' hI
  have hImul : ∀ s ∈ L.restrictSubalgebra R, ∀ i ∈ I', s * i ∈ I' := fun s hs i hi => by
    rw [← hI]; exact Submodule.smul_mem _ (⟨s, hs⟩ : L.restrictSubalgebra R) (Submodule.subset_span hi)
  have hI0 : (0 : L.FormField) ∈ I' := by rw [← hI]; exact Submodule.zero_mem _
  have hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I' := fun i hi j hj => by
    rw [← hI]; exact Submodule.add_mem _ (Submodule.subset_span hi) (Submodule.subset_span hj)
  have hO : L.integerImage ⊆ L.restrictSubalgebra R := by
    rintro y ⟨x, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x, hle⟩ : g.vE.integer)
  ext y
  constructor
  · intro hy
    have hy' : L.incl y ∈ Submodule.span R (L.incl '' I') := hy
    rcases hR with hC | ⟨_, hP⟩
    · rw [hC] at hy'
      exact L.mem_of_inclusion_mem_span_baseChangeSubalgebra _ hS hL hO hImul hI0 hIadd hy'
    · rw [hP] at hy'
      by_cases htop : L.extendedMaxIdeal (L.restrictSubalgebra R) = ⊤
      · rw [L.baseChangePoint_eq_of_extendedMaxIdeal_eq_top _ htop] at hy'
        exact L.mem_of_inclusion_mem_span_baseChangeSubalgebra _ hS hL hO hImul hI0 hIadd hy'
      · exact L.mem_of_inclusion_mem_span_baseChangePoint _ hS hL hO hImul hI0 hIadd
          (L.extendedMaxIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)) hy'
  · intro hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals
