import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MaximalIdealBaseChange
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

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

theorem FunctionFieldForm.mem_baseChangeLocalization_of_mem (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    x ∈ L.baseChangeLocalization S :=
  Algebra.subset_adjoin (Or.inl hx)

theorem FunctionFieldForm.isVertical_baseChangeLocalization (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField) (hmax : (L.extendedMaximalIdeal S).IsMaximal) :
    IsVertical g (L.baseChangeLocalization S) := by
  refine ⟨L.mem_baseChangeLocalization_of_mem S (L.algebraMap_mem_baseChangeSubalgebra S g.π_lt.le), fun ⟨_, hne, hinv⟩ => ?_⟩
  obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime hinv
  apply hb
  have : b = ⟨algebraMap g.Eb K g.π, L.algebraMap_mem_baseChangeSubalgebra S g.π_lt.le⟩ * a :=
    Subtype.ext (by push_cast; rw [← h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul])
  rw [this]
  exact Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaximalIdeal S g.π_lt)

theorem FunctionFieldForm.comapSubalgebra_baseChangeLocalization (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) (L : FunctionFieldForm g K) (S : Subalgebra kk L.formField)
    (hO : L.subfieldIntegers ⊆ S) (hmax : (L.extendedMaximalIdeal S).IsMaximal) : L.comapSubalgebra (L.baseChangeLocalization S) = S := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, b, hb, h⟩ := exists_mul_eq_of_mem_localizationAt_of_isPrime hmax.isPrime (show L.incl y ∈ L.baseChangeLocalization S from hy)
    obtain ⟨n1, c1, s1, hc1, hs1, hbr⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S b.2
    obtain ⟨n2, c2, s2, hc2, hs2, har⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S a.2
    have hC : ∀ i, g.vE (Fin.append c1 c2 i) ≤ 1 := fun i => by
      induction i using Fin.addCases with
      | left i => simpa using hc1 i
      | right i => simpa using hc2 i
    obtain ⟨m, e, a', α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_basis_decomposition_of_valuation_le_one hS (Fin.append c1 c2) hC
    have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_subfieldIntegers_of_embedding_eq_algebraMap (ha i j) (hα i j))
    set tb : Fin (n1 + n2) → L.formField := Fin.append s1 fun _ => 0 with htb
    set ta : Fin (n1 + n2) → L.formField := Fin.append (fun _ => 0) s2 with hta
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
    choose r hr using fun j => g.res (e j) (hele j)
    have hβS : (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i) ∈ S :=
      Subalgebra.sum_mem _ fun j _ => S.mul_mem (S.algebraMap_mem _) (hBS j)
    have hdiff : b - ⟨L.incl (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i), L.embedding_mem_baseChangeSubalgebra S hβS⟩ =
        ∑ j, (⟨algebraMap g.Eb K (e j - algebraMap kk g.Eb (r j)), L.algebraMap_mem_baseChangeSubalgebra S (hr j).le⟩ : L.baseChangeSubalgebra S) *
          ⟨L.incl (∑ i, α i j * tb i), L.embedding_mem_baseChangeSubalgebra S (hBS j)⟩ := by
      apply Subtype.ext
      push_cast
      rw [hbB]
      simp only [map_sum, map_mul, L.compat, map_sub, sub_mul, Finset.sum_sub_distrib]
    have hdn : b - ⟨L.incl (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i), L.embedding_mem_baseChangeSubalgebra S hβS⟩ ∈
        L.extendedMaximalIdeal S := by
      rw [hdiff]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (L.algebraMap_mem_extendedMaximalIdeal S (hr j))
    have hβU : (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i) ∉ Desingularization.LogRegularModels.nonUnits S := fun hn =>
      hb (by simpa using (L.extendedMaximalIdeal S).add_mem hdn (L.embedding_mem_extendedMaximalIdeal_of_mem_nonUnits S hn))
    obtain ⟨hβ0, hβi⟩ := ne_zero_and_inv_mem_of_notMem_nonUnits S hβS hβU
    have hyβ : y * (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i) ∈ S := by
      rw [Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun j _ => ?_
      rw [mul_left_comm, hyB j]
      exact S.mul_mem (S.algebraMap_mem _) (hAS j)
    have : y = (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i)⁻¹ *
        (y * (∑ j, algebraMap kk L.formField (r j) * ∑ i, α i j * tb i)) := by
      rw [mul_left_comm, inv_mul_cancel₀ hβ0, mul_one]
    rw [this]
    exact S.mul_mem hβi hyβ
  · intro hy
    exact L.mem_baseChangeLocalization_of_mem S (L.embedding_mem_baseChangeSubalgebra S hy)

theorem extendedMaximalIdealIsMaximal_of_linearDisjointSymm (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) : ExtendedMaximalIdealIsMaximal.{u} := by
  intro kk _ g K _ _ L S hO hpi hadd
  have hmax := L.extendedMaximalIdeal_isMaximal_of_one_notMem S (L.one_notMem_extendedMaximalIdeal hS hL S hO hpi hadd)
  have hdn := L.comapSubalgebra_baseChangeLocalization hS hL S hO hmax
  exact ⟨hmax, hdn, L.isVertical_baseChangeLocalization S hmax, by unfold IsPointDefinedOver; rw [hdn]⟩
end

end Desingularization.SemistableReduction.LevelSubrings
