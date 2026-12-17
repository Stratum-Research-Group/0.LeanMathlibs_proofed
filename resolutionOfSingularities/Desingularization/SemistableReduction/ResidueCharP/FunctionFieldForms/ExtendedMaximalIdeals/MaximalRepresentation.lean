import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.exists_sum_eq_sum_linearIndepOverLevelField (hS : IntegersSplitOverLevelIntegers.{u}) (L : FunctionFieldForm g K) {n : ℕ} (c : Fin n → g.Eb) (hc : ∀ i, g.vE (c i) ≤ 1) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb) (α : Fin n → Fin (m + 1) → L.FormField),
      e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧ LinearIndepOverLevelField L.toDiscreteSubfieldOver e ∧ (∀ i j, a i j ∈ L.E ∧ g.vE (a i j) ≤ 1) ∧
      (∀ i j, L.incl (α i j) = algebraMap g.Eb K (a i j)) ∧ (∀ i, c i = ∑ j, a i j * e j) ∧
      ∀ t : Fin n → L.FormField, ∑ i, algebraMap g.Eb K (c i) * L.incl (t i) =
        ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * t i) := by
  obtain ⟨m, e, a, he0, hle, hind, ha, hcd⟩ := hS kk g L.toDiscreteSubfieldOver n c hc
  choose α hα using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (ha i j).1
  refine ⟨m, e, a, α, he0, hle, hind, ha, hα, hcd, fun t => ?_⟩
  simp only [hcd, map_sum, map_mul, hα, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem FunctionFieldForm.mem_integerImage_of_inclusion_eq_algebraMap (L : FunctionFieldForm g K) {a : g.Eb} {α : L.FormField} (ha : a ∈ L.E ∧ g.vE a ≤ 1)
    (hα : L.incl α = algebraMap g.Eb K a) : α ∈ L.integerImage := ⟨a, ha.1, ha.2, hα⟩

def FunctionFieldForm.HasMaximalRepresentation (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (x : K) : Prop :=
  ∃ (n : ℕ) (c : Fin n → g.Eb) (t : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1) ∧ (∀ i, t i ∈ S) ∧
    (∀ i, t i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S ∨ g.vE (c i) < 1) ∧ x = ∑ i, algebraMap g.Eb K (c i) * L.incl (t i)

theorem FunctionFieldForm.hasMaximalRepresentation_zero (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.HasMaximalRepresentation S 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem FunctionFieldForm.hasMaximalRepresentation_add (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x y : K} (hx : L.HasMaximalRepresentation S x) (hy : L.HasMaximalRepresentation S y) :
    L.HasMaximalRepresentation S (x + y) := by
  obtain ⟨n, c, t, h1, h2, h3, rfl⟩ := hx
  obtain ⟨n', c', t', h1', h2', h3', rfl⟩ := hy
  refine ⟨n + n', Fin.append c c', Fin.append t t', fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right i => simpa using h1' i
  · induction i using Fin.addCases with
    | left i => simpa using h2 i
    | right i => simpa using h2' i
  · induction i using Fin.addCases with
    | left i => simpa using h3 i
    | right i => simpa using h3' i
  · rw [Fin.sum_univ_add]; simp

theorem FunctionFieldForm.hasMaximalRepresentation_algebraMap_mul (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {d : g.Eb} {u : L.FormField} (hd : g.vE d ≤ 1)
    (hu : u ∈ S) {x : K} (hx : L.HasMaximalRepresentation S x) : L.HasMaximalRepresentation S (algebraMap g.Eb K d * L.incl u * x) := by
  obtain ⟨n, c, t, h1, h2, h3, rfl⟩ := hx
  refine ⟨n, fun i => d * c i, fun i => u * t i, fun i => ?_, fun i => S.mul_mem hu (h2 i), fun i => ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' hd (h1 i)
  · refine (h3 i).imp (mul_mem_nonunitsIn_left S hu) fun h => ?_
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hd) h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]; ring

theorem FunctionFieldForm.hasMaximalRepresentation_sum (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {N : ℕ} (f : Fin N → K)
    (hf : ∀ i, L.HasMaximalRepresentation S (f i)) : L.HasMaximalRepresentation S (∑ i, f i) :=
  Finset.sum_induction f (L.HasMaximalRepresentation S) (fun _ _ ha hb => L.hasMaximalRepresentation_add S ha hb) (L.hasMaximalRepresentation_zero S) fun i _ => hf i

theorem FunctionFieldForm.hasMaximalRepresentation_of_mem_extendedMaxIdeal (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (x : L.baseChangeSubalgebra S) (hx : x ∈ L.extendedMaxIdeal S) :
    L.HasMaximalRepresentation S x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, ht, h⟩ | ⟨c, hc, h⟩
    · exact ⟨1, fun _ => 1, fun _ => t, fun _ => by simp, fun _ => ht.1, fun _ => Or.inl ht, by simp [← h]⟩
    · exact ⟨1, fun _ => c, fun _ => 1, fun _ => hc.le, fun _ => S.one_mem, fun _ => Or.inr hc, by simp [h]⟩
  | zero => exact L.hasMaximalRepresentation_zero S
  | add x y _ _ hx hy => exact L.hasMaximalRepresentation_add S hx hy
  | smul a x _ hx =>
    obtain ⟨n, d, u, hd, hu, ha⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S a.2
    have : ((a • x : L.baseChangeSubalgebra S) : K) = ∑ i, algebraMap g.Eb K (d i) * L.incl (u i) * x := by
      rw [smul_eq_mul, Subalgebra.coe_mul, ha, Finset.sum_mul]
    rw [this]
    exact L.hasMaximalRepresentation_sum S _ fun i => L.hasMaximalRepresentation_algebraMap_mul S (hd i) (hu i) hx

theorem FunctionFieldForm.not_hasMaximalRepresentation_one (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)
    (hO : L.integerImage ⊆ S) (hpi : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)
    (hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) : ¬ L.HasMaximalRepresentation S 1 := by
  rintro ⟨n, c, t, h1, h2, h3, h⟩
  obtain ⟨m, e, a, α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField hS c h1
  have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_integerImage_of_inclusion_eq_algebraMap (ha i j) (hα i j))
  have hy := hL kk g K L (m + 1) e (fun j => (∑ i, α i j * t i) - if j = 0 then 1 else 0) hind (by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hdec t, ← h, Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [he0])
  have hβ : ∀ j, ∑ i, α i j * t i = if j = 0 then 1 else 0 := fun j => sub_eq_zero.1 (hy j)
  choose r hrE hr1 hr using fun j => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (e j) (hele j)
  have hr1' : ∀ j, g.vE (r j) ≤ 1 := fun j => by rcases hr1 j with h | h <;> simp [h]
  let ρ' : Fin (m + 1) → L.FormField := fun j => algebraMap L.E L.FormField ⟨r j, L.le (hrE j)⟩
  have hρS : ∀ j, ρ' j ∈ S := fun j => S.algebraMap_mem (⟨⟨r j, L.le (hrE j)⟩, hr1' j⟩ : L.valuation.integer)
  have hρi : ∀ j, L.incl (ρ' j) = algebraMap g.Eb K (r j) := fun j => L.compat ⟨r j, L.le (hrE j)⟩
  have hbS : ∀ i, (∑ j, ρ' j * α i j) ∈ S := fun i =>
    Subalgebra.sum_mem _ fun j _ => S.mul_mem (hρS j) (hαS i j)
  have hbt : ∀ i, (∑ j, ρ' j * α i j) * t i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
    intro i
    rcases h3 i with hn | hlt
    · exact mul_mem_nonunitsIn_left S (hbS i) hn
    · have hxE : (∑ j, r j * a i j) ∈ L.E :=
        sum_mem fun j _ => L.E.mul_mem (L.le (hrE j)) (ha i j).1
      have hdiff : g.vE (c i - ∑ j, r j * a i j) < 1 := by
        have : c i - ∑ j, r j * a i j = ∑ j, (e j - r j) * a i j := by
          rw [hcd i, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (ha i j).2) (hr j)
      have hxlt : g.vE (∑ j, r j * a i j) < 1 := by
        rw [← sub_sub_cancel (c i) (∑ j, r j * a i j)]
        exact (g.vE.map_sub _ _).trans_lt (max_lt hlt hdiff)
      have hincl : L.incl (∑ j, ρ' j * α i j) =
          algebraMap g.Eb K (∑ j, r j * a i j) := by
        simp only [map_sum, map_mul, hρi, hα]
      rw [mul_comm]
      exact mul_mem_nonunitsIn_left S (h2 i) (L.mem_nonunitsIn_of_valuation_lt_one S hO hpi hxE hxlt hincl)
  have hsum := sum_mem_nonunitsIn_of_add_mem S hadd Finset.univ _ fun i _ => hbt i
  have heq : ∑ i, (∑ j, ρ' j * α i j) * t i = ρ' 0 := by
    have : ∑ i, (∑ j, ρ' j * α i j) * t i =
        ∑ j, ρ' j * ∑ i, α i j * t i := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [this]
    simp [hβ]
  rw [heq] at hsum
  have hr0 : r 0 ≠ 0 := by
    intro h0
    have := hr 0
    rw [he0, h0, sub_zero, map_one] at this
    exact lt_irrefl _ this
  have hv0 : g.vE (r 0) = 1 := (hr1 0).resolve_left hr0
  have hinv : L.valuation (⟨r 0, L.le (hrE 0)⟩ : L.E)⁻¹ ≤ 1 := by
    rw [map_inv₀]; show (g.vE (r 0))⁻¹ ≤ 1; rw [hv0, inv_one]
  exact hsum.2 ⟨hρS 0, (map_ne_zero _).2 (fun h => hr0 (congrArg Subtype.val h)), by
    show (algebraMap L.E L.FormField ⟨r 0, L.le (hrE 0)⟩)⁻¹ ∈ S
    rw [← map_inv₀]; exact S.algebraMap_mem (⟨(⟨r 0, L.le (hrE 0)⟩ : L.E)⁻¹, hinv⟩ : L.valuation.integer)⟩

theorem FunctionFieldForm.one_notMem_extendedMaxIdeal (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)
    (hO : L.integerImage ⊆ S) (hpi : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S)
    (hadd : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, ∀ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S, a + b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    (1 : L.baseChangeSubalgebra S) ∉ L.extendedMaxIdeal S := fun h =>
  L.not_hasMaximalRepresentation_one hS hL S hO hpi hadd (by simpa using L.hasMaximalRepresentation_of_mem_extendedMaxIdeal S 1 h)
end

end Desingularization.SemistableReduction.LevelIdeals
