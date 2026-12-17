import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BaseChangePoint
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def FunctionFieldForm.HasIntegralRepresentation (L : FunctionFieldForm g K) (I' : Set L.FormField) (x : K) : Prop :=
  ∃ (n : ℕ) (c : Fin n → g.Eb) (t : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1) ∧ (∀ i, t i ∈ I') ∧
    x = ∑ i, algebraMap g.Eb K (c i) * L.incl (t i)

variable (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {I' : Set L.FormField}

theorem FunctionFieldForm.hasIntegralRepresentation_zero : L.HasIntegralRepresentation I' 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem FunctionFieldForm.hasIntegralRepresentation_add {x y : K} (hx : L.HasIntegralRepresentation I' x) (hy : L.HasIntegralRepresentation I' y) : L.HasIntegralRepresentation I' (x + y) := by
  obtain ⟨n, c, t, h1, h2, rfl⟩ := hx
  obtain ⟨n', c', t', h1', h2', rfl⟩ := hy
  refine ⟨n + n', Fin.append c c', Fin.append t t', fun i => ?_, fun i => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right i => simpa using h1' i
  · induction i using Fin.addCases with
    | left i => simpa using h2 i
    | right i => simpa using h2' i
  · rw [Fin.sum_univ_add]; simp

theorem FunctionFieldForm.hasIntegralRepresentation_sum {N : ℕ} (f : Fin N → K) (hf : ∀ i, L.HasIntegralRepresentation I' (f i)) : L.HasIntegralRepresentation I' (∑ i, f i) :=
  Finset.sum_induction f (L.HasIntegralRepresentation I') (fun _ _ ha hb => L.hasIntegralRepresentation_add ha hb) L.hasIntegralRepresentation_zero fun i _ => hf i

theorem FunctionFieldForm.hasIntegralRepresentation_mul (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') {x a : K} (hx : L.HasIntegralRepresentation I' x)
    (ha : a ∈ L.baseChangeSubalgebra S) : L.HasIntegralRepresentation I' (a * x) := by
  obtain ⟨n, d, u, hd, hu, rfl⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S ha
  rw [Finset.sum_mul]
  refine L.hasIntegralRepresentation_sum _ fun j => ?_
  obtain ⟨m, c, t, h1, h2, rfl⟩ := hx
  refine ⟨m, fun i => d j * c i, fun i => u j * t i, fun i => ?_, fun i => hImul _ (hu j) _ (h2 i), ?_⟩
  · rw [map_mul]; exact mul_le_one' (hd j) (h1 i)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]; ring

theorem FunctionFieldForm.hasIntegralRepresentation_of_mem_span (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') {x : K}
    (hx : x ∈ Submodule.span (L.baseChangeSubalgebra S) (L.incl '' I')) : L.HasIntegralRepresentation I' x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨1, fun _ => 1, fun _ => i, fun _ => by simp, fun _ => hi, by simp⟩
  | zero => exact L.hasIntegralRepresentation_zero
  | add x y _ _ hx hy => exact L.hasIntegralRepresentation_add hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact L.hasIntegralRepresentation_mul S hImul hx a.2

theorem FunctionFieldForm.exists_coordinates_mul_mem_of_hasIntegralRepresentation (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (hO : L.integerImage ⊆ S)
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hI0 : (0 : L.FormField) ∈ I')
    (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I') {y : L.FormField} {b : K} (hb : b ∈ L.baseChangeSubalgebra S)
    (hy : L.HasIntegralRepresentation I' (L.incl y * b)) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (β : Fin (m + 1) → L.FormField), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      (∀ j, β j ∈ S) ∧ (∀ j, y * β j ∈ I') ∧ b = ∑ j, algebraMap g.Eb K (e j) * L.incl (β j) := by
  have hIsum : ∀ {N : ℕ} (f : Fin N → L.FormField), (∀ i, f i ∈ I') → ∑ i, f i ∈ I' := fun f hf =>
    Finset.sum_induction f (· ∈ I') (fun a b ha hb => hIadd a ha b hb) hI0 fun i _ => hf i
  obtain ⟨n1, c1, s1, hc1, hs1, hbr⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S hb
  obtain ⟨n2, c2, s2, hc2, hs2, har⟩ := hy
  have hC : ∀ i, g.vE (Fin.append c1 c2 i) ≤ 1 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa using hc1 i
    | right i => simpa using hc2 i
  obtain ⟨m, e, a', α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField hS (Fin.append c1 c2) hC
  have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_integerImage_of_inclusion_eq_algebraMap (ha i j) (hα i j))
  have hbB : b = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * Fin.append s1 (fun _ => 0) i) := by
    rw [← hdec, Fin.sum_univ_add, hbr]; simp
  have haA : L.incl y * b = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * Fin.append (fun _ => 0) s2 i) := by
    rw [← hdec, Fin.sum_univ_add, har]; simp
  have hy0 := hL kk g K L (m + 1) e (fun j => y * (∑ i, α i j * Fin.append s1 (fun _ => 0) i) -
      ∑ i, α i j * Fin.append (fun _ => 0) s2 i) hind (by
    have : ∑ j, algebraMap g.Eb K (e j) * L.incl (y * (∑ i, α i j * Fin.append s1 (fun _ => 0) i) -
        ∑ i, α i j * Fin.append (fun _ => 0) s2 i) = L.incl y * b - L.incl y * b := by
      nth_rewrite 2 [haA]; rw [hbB]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_sub, map_mul]; ring
    rw [this, sub_self])
  refine ⟨m, e, fun j => ∑ i, α i j * Fin.append s1 (fun _ => 0) i, he0, hele, fun j => ?_, fun j => ?_, hbB⟩
  · refine Subalgebra.sum_mem _ fun i _ => S.mul_mem (hαS i j) ?_
    induction i using Fin.addCases with
    | left i => simpa using hs1 i
    | right i => simpa using S.zero_mem
  · rw [sub_eq_zero.1 (hy0 j)]
    refine hIsum _ fun i => hImul _ (hαS i j) _ ?_
    induction i using Fin.addCases with
    | left i => simpa using hI0
    | right i => simpa using hs2 i

theorem FunctionFieldForm.mem_of_inclusion_mem_span_baseChangeSubalgebra (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (hO : L.integerImage ⊆ S)
    (hImul : ∀ s ∈ S, ∀ i ∈ I', s * i ∈ I') (hI0 : (0 : L.FormField) ∈ I')
    (hIadd : ∀ i ∈ I', ∀ j ∈ I', i + j ∈ I') {y : L.FormField}
    (hy : L.incl y ∈ Submodule.span (L.baseChangeSubalgebra S) (L.incl '' I')) : y ∈ I' := by
  have h1 : L.HasIntegralRepresentation I' (L.incl y * 1) := by rw [mul_one]; exact L.hasIntegralRepresentation_of_mem_span S hImul hy
  obtain ⟨m, e, β, he0, hele, hβS, hyβ, hb⟩ := L.exists_coordinates_mul_mem_of_hasIntegralRepresentation S hS hL hO hImul hI0 hIadd (L.baseChangeSubalgebra S).one_mem h1
  obtain ⟨m', e', a', α, he0', hele', hind, ha, hα, hcd, hdec⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField hS e hele
  have hy0 := hL kk g K L (m' + 1) e' (fun k => (∑ j, α j k * β j) - if k = 0 then 1 else 0) hind (by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hdec β, ← hb, Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [he0'])
  have hk : ∀ k, ∑ j, α j k * β j = if k = 0 then 1 else 0 := fun k => sub_eq_zero.1 (hy0 k)
  have : y = ∑ j, α j 0 * (y * β j) := by
    calc y = y * ∑ j, α j 0 * β j := by rw [hk 0, if_pos rfl, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact Finset.sum_induction _ (· ∈ I') (fun a b ha hb => hIadd a ha b hb) hI0 fun j _ =>
    hImul _ (hO (L.mem_integerImage_of_inclusion_eq_algebraMap (ha j 0) (hα j 0))) _ (hyβ j)
end

end Desingularization.SemistableReduction.LevelIdeals
