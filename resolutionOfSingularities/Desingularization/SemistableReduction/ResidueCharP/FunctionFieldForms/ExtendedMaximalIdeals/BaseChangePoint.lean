import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MaximalRepresentation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_mul_eq_of_mem_localizationAt_of_isPrime {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : ∃ a b : A, b ∉ p ∧ x * b = a := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      exact ⟨1, b, hb, by simp [hb0]⟩
  | algebraMap r => exact ⟨algebraMap _ A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun hm => (hp.mem_or_mem hm).elim hb hb', ?_⟩
    push_cast; rw [← h, ← h']; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, h⟩ := hx
    obtain ⟨a', b', hb', h'⟩ := hy
    refine ⟨a * a', b * b', fun hm => (hp.mem_or_mem hm).elim hb hb', ?_⟩
    push_cast; rw [← h, ← h']; ring

theorem FunctionFieldForm.mem_baseChangePoint_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    x ∈ L.baseChangePoint S :=
  Algebra.subset_adjoin (Or.inl hx)

theorem FunctionFieldForm.isVertical_baseChangePoint (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (hmax : (L.extendedMaxIdeal S).IsMaximal) :
    IsVertical g (L.baseChangePoint S) := by
  refine ⟨L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S (L.algebraMap_mem_baseChangeSubalgebra S g.π_lt.le), fun ⟨_, hne, hinv⟩ => ?_⟩
  obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime hinv
  apply hb
  have : b = ⟨algebraMap g.Eb K g.π, L.algebraMap_mem_baseChangeSubalgebra S g.π_lt.le⟩ * a :=
    Subtype.ext (by push_cast; rw [← h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul])
  rw [this]
  exact Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaxIdeal S g.π_lt)

theorem FunctionFieldForm.restrictSubalgebra_baseChangePoint (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)
    (hO : L.integerImage ⊆ S) (hmax : (L.extendedMaxIdeal S).IsMaximal) : L.restrictSubalgebra (L.baseChangePoint S) = S := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime (show L.incl y ∈ L.baseChangePoint S from hy)
    obtain ⟨n1, c1, s1, hc1, hs1, hbr⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S b.2
    obtain ⟨n2, c2, s2, hc2, hs2, har⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S a.2
    have hC : ∀ i, g.vE (Fin.append c1 c2 i) ≤ 1 := fun i => by
      induction i using Fin.addCases with
      | left i => simpa using hc1 i
      | right i => simpa using hc2 i
    obtain ⟨m, e, a', α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField hS (Fin.append c1 c2) hC
    have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_integerImage_of_inclusion_eq_algebraMap (ha i j) (hα i j))
    set tb : Fin (n1 + n2) → L.FormField := Fin.append s1 fun _ => 0 with htb
    set ta : Fin (n1 + n2) → L.FormField := Fin.append (fun _ => 0) s2 with hta
    have htbS : ∀ i, tb i ∈ S := fun i => by
      induction i using Fin.addCases with
      | left i => simpa [htb] using hs1 i
      | right i => simpa [htb] using S.zero_mem
    have htaS : ∀ i, ta i ∈ S := fun i => by
      induction i using Fin.addCases with
      | left i => simpa [hta] using S.zero_mem
      | right i => simpa [hta] using hs2 i
    have hbB : (b : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * tb i) := by
      rw [← hdec, Fin.sum_univ_add, hbr]; simp [htb]
    have haA : (a : K) = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * ta i) := by
      rw [← hdec, Fin.sum_univ_add, har]; simp [hta]
    have hBS : ∀ j, (∑ i, α i j * tb i) ∈ S := fun j =>
      Subalgebra.sum_mem _ fun i _ => S.mul_mem (hαS i j) (htbS i)
    have hAS : ∀ j, (∑ i, α i j * ta i) ∈ S := fun j =>
      Subalgebra.sum_mem _ fun i _ => S.mul_mem (hαS i j) (htaS i)
    have hy0 := hL kk g K L (m + 1) e (fun j => y * (∑ i, α i j * tb i) - ∑ i, α i j * ta i) hind (by
      have : ∑ j, algebraMap g.Eb K (e j) * L.incl (y * (∑ i, α i j * tb i) - ∑ i, α i j * ta i) =
          L.incl y * b - a := by
        rw [hbB, haA, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [map_sub, map_mul]; ring
      rw [this, h, sub_self])
    have hyB : ∀ j, y * (∑ i, α i j * tb i) = ∑ i, α i j * ta i := fun j => sub_eq_zero.1 (hy0 j)
    choose r hrE hr1 hr using fun j => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (e j) (hele j)
    have hr1' : ∀ j, g.vE (r j) ≤ 1 := fun j => by rcases hr1 j with h | h <;> simp [h]
    let ρ' : Fin (m + 1) → L.FormField := fun j => algebraMap L.E L.FormField ⟨r j, L.le (hrE j)⟩
    have hρS : ∀ j, ρ' j ∈ S := fun j => S.algebraMap_mem (⟨⟨r j, L.le (hrE j)⟩, hr1' j⟩ : L.valuation.integer)
    have hρi : ∀ j, L.incl (ρ' j) = algebraMap g.Eb K (r j) := fun j => L.compat ⟨r j, L.le (hrE j)⟩
    have hβS : (∑ j, ρ' j * ∑ i, α i j * tb i) ∈ S :=
      Subalgebra.sum_mem _ fun j _ => S.mul_mem (hρS j) (hBS j)
    have hdiff : b - ⟨L.incl (∑ j, ρ' j * ∑ i, α i j * tb i), L.inclusion_mem_baseChangeSubalgebra S hβS⟩ =
        ∑ j, (⟨algebraMap g.Eb K (e j - r j), L.algebraMap_mem_baseChangeSubalgebra S (hr j).le⟩ : L.baseChangeSubalgebra S) *
          ⟨L.incl (∑ i, α i j * tb i), L.inclusion_mem_baseChangeSubalgebra S (hBS j)⟩ := by
      apply Subtype.ext
      push_cast
      rw [hbB]
      simp only [map_sum, map_mul, hρi, map_sub, sub_mul, Finset.sum_sub_distrib]
    have hdn : b - ⟨L.incl (∑ j, ρ' j * ∑ i, α i j * tb i), L.inclusion_mem_baseChangeSubalgebra S hβS⟩ ∈
        L.extendedMaxIdeal S := by
      rw [hdiff]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaxIdeal S (hr j))
    have hβU : (∑ j, ρ' j * ∑ i, α i j * tb i) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := fun hn =>
      hb (by simpa using (L.extendedMaxIdeal S).add_mem hdn (L.inclusion_mem_extendedMaxIdeal_of_mem_nonunitsIn S hn))
    obtain ⟨hβ0, hβi⟩ := ne_zero_and_inv_mem_of_notMem_nonunitsIn S hβS hβU
    have hyβ : y * (∑ j, ρ' j * ∑ i, α i j * tb i) ∈ S := by
      rw [Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun j _ => ?_
      rw [mul_left_comm, hyB j]
      exact S.mul_mem (hρS j) (hAS j)
    have : y = (∑ j, ρ' j * ∑ i, α i j * tb i)⁻¹ *
        (y * (∑ j, ρ' j * ∑ i, α i j * tb i)) := by
      rw [mul_left_comm, inv_mul_cancel₀ hβ0, mul_one]
    rw [this]
    exact S.mul_mem hβi hyβ
  · intro hy
    exact L.mem_baseChangePoint_of_mem_baseChangeSubalgebra S (L.inclusion_mem_baseChangeSubalgebra S hy)

theorem isMaximalIdealOfLocalForm_of_split (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : IsMaximalIdealOfLocalForm.{u} := by
  intro kk _ g K _ _ L S hpi hadd
  have hO := L.integerImage_subset S
  have hmax := L.extendedMaxIdeal_isMaximal_of_one_notMem S (L.one_notMem_extendedMaxIdeal hS hL S hO hpi hadd)
  have hdn := L.restrictSubalgebra_baseChangePoint hS hL S hO hmax
  exact ⟨hmax, hdn, L.isVertical_baseChangePoint S hmax, by unfold IsPointDefinedOverForm; rw [hdn]⟩
end

end Desingularization.SemistableReduction.LevelIdeals
