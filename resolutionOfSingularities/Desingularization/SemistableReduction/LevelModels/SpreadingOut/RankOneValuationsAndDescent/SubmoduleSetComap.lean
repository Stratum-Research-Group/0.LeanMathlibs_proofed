import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K)

def IsSubmoduleSet {F : Type u} [Field F] [Algebra kk F] (S : Subalgebra kk F) (X' : Set F) : Prop :=
  (0 : F) ∈ X' ∧ (∀ i ∈ X', ∀ j ∈ X', i + j ∈ X') ∧ ∀ s ∈ S, ∀ i ∈ X', s * i ∈ X'

theorem IsSubmoduleSet.sum_mem {F : Type u} [Field F] [Algebra kk F] {S : Subalgebra kk F} {X' : Set F} (h : IsSubmoduleSet S X')
    {N : ℕ} (f : Fin N → F) (hf : ∀ i, f i ∈ X') : ∑ i, f i ∈ X' :=
  Finset.sum_induction f (· ∈ X') (fun a b ha hb => h.2.1 a ha b hb) h.1 fun i _ => hf i

theorem FunctionFieldForm.isIntegralCombination_mono {X' Y' : Set L.formField} (hXY : X' ⊆ Y') {z : K} (h : L.IsIntegralCombination X' z) : L.IsIntegralCombination Y' z := by
  obtain ⟨n, c, t, h1, h2, rfl⟩ := h
  exact ⟨n, c, t, h1, fun i => hXY (h2 i), rfl⟩

theorem FunctionFieldForm.isIntegralCombination_inter (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) (S : Subalgebra kk L.formField) (hO : L.subfieldIntegers ⊆ S)
    {X' Y' : Set L.formField} (hX : IsSubmoduleSet S X') (hY : IsSubmoduleSet S Y') {z : K} (h1 : L.IsIntegralCombination X' z) (h2 : L.IsIntegralCombination Y' z) :
    L.IsIntegralCombination (X' ∩ Y') z := by
  obtain ⟨n1, c1, s1, hc1, hs1, hz1⟩ := h1
  obtain ⟨n2, c2, s2, hc2, hs2, hz2⟩ := h2
  have hC : ∀ i, g.vE (Fin.append c1 c2 i) ≤ 1 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa using hc1 i
    | right i => simpa using hc2 i
  obtain ⟨m, e, a', α, he0, hele, hind, ha, hα, hcd, hdec⟩ := L.exists_basis_decomposition_of_valuation_le_one hS (Fin.append c1 c2) hC
  have hαS : ∀ i j, α i j ∈ S := fun i j => hO (L.mem_subfieldIntegers_of_embedding_eq_algebraMap (ha i j) (hα i j))
  have hA : z = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * Fin.append s1 (fun _ => 0) i) := by
    rw [← hdec, Fin.sum_univ_add, hz1]; simp
  have hB : z = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * Fin.append (fun _ => 0) s2 i) := by
    rw [← hdec, Fin.sum_univ_add, hz2]; simp
  have hy0 := hL kk g K L (m + 1) e (fun j => (∑ i, α i j * Fin.append s1 (fun _ => 0) i) -
      ∑ i, α i j * Fin.append (fun _ => 0) s2 i) hind (by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hA, ← hB, sub_self])
  refine ⟨m + 1, e, fun j => ∑ i, α i j * Fin.append s1 (fun _ => 0) i, hele, fun j => ⟨?_, ?_⟩, hA⟩
  · refine hX.sum_mem _ fun i => hX.2.2 _ (hαS i j) _ ?_
    induction i using Fin.addCases with
    | left i => simpa using hs1 i
    | right i => simpa using hX.1
  · show (∑ i, α i j * Fin.append s1 (fun _ => 0) i) ∈ Y'
    rw [sub_eq_zero.1 (hy0 j)]
    refine hY.sum_mem _ fun i => hY.2.2 _ (hαS i j) _ ?_
    induction i using Fin.addCases with
    | left i => simpa using hY.1
    | right i => simpa using hs2 i

theorem FunctionFieldForm.mem_span_of_isIntegralCombination (R : Subalgebra g.vE.integer K) {X' : Set L.formField} {z : K} (h : L.IsIntegralCombination X' z) :
    z ∈ Submodule.span R (L.incl '' X') := by
  obtain ⟨n, c, t, h1, h2, rfl⟩ := h
  refine Submodule.sum_mem _ fun i _ => ?_
  have := Submodule.smul_mem (Submodule.span R (L.incl '' X')) (⟨algebraMap g.Eb K (c i),
    R.algebraMap_mem (⟨c i, h1 i⟩ : g.vE.integer)⟩ : R) (Submodule.subset_span ⟨t i, h2 i, rfl⟩)
  simpa [Subalgebra.smul_def] using this

theorem FunctionFieldForm.exists_denominator_isIntegralCombination (R : Subalgebra g.vE.integer K) (hP : IsPointDefinedOver L R) {X' : Set L.formField}
    (hX : IsSubmoduleSet (L.comapSubalgebra R) X') {x : K} (hx : x ∈ Submodule.span R (L.incl '' X')) :
    ∃ b : K, b ∈ L.baseChangeSubalgebra (L.comapSubalgebra R) ∧ b ≠ 0 ∧ b⁻¹ ∈ R ∧ L.IsIntegralCombination X' (x * b) := by
  have e : ∀ y, y ∈ L.baseChangeLocalization (L.comapSubalgebra R) → y ∈ R := fun y hy => by rw [hP]; exact hy
  have hx' : x ∈ Submodule.span (L.baseChangeLocalization (L.comapSubalgebra R)) (L.incl '' X') := by rw [← hP]; exact hx
  by_cases htop : L.extendedMaximalIdeal (L.comapSubalgebra R) = ⊤
  · rw [L.baseChangeLocalization_eq_of_eq_top _ htop] at hx'
    refine ⟨1, (L.baseChangeSubalgebra _).one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem, ?_⟩
    rw [mul_one]; exact L.isIntegralCombination_of_mem_span _ hX.2.2 hx'
  · have hmax := L.extendedMaximalIdeal_isMaximal_of_one_notMem _ fun h1 => htop ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨b, hb, h⟩ := L.exists_mul_isIntegralCombination_of_mem_span _ hX.2.2 hmax hx'
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
    exact ⟨b, b.2, hb0, e _ (inv_mem_localizationAt_of_not_mem_ideal (p := L.extendedMaximalIdeal (L.comapSubalgebra R)) hb), h⟩

theorem FunctionFieldForm.isSubmoduleSet_comapSet (R : Subalgebra g.vE.integer K) {I : Set K} (hI : IsIdealDefinedOver L R I) : IsSubmoduleSet (L.comapSubalgebra R) (L.comapSet I) := by
  have hI' : ∀ z, z ∈ I ↔ z ∈ Submodule.span R (L.incl '' L.comapSet I) := fun z => by
    constructor
    · intro hz; rw [hI] at hz; exact hz
    · intro hz; have : z ∈ L.spanImage R (L.comapSet I) := hz; rw [← hI] at this; exact this
  refine ⟨?_, fun i hi j hj => ?_, fun s hs i hi => ?_⟩
  · show L.incl 0 ∈ I; rw [map_zero, hI']; exact Submodule.zero_mem _
  · show L.incl (i + j) ∈ I
    rw [map_add, hI']; exact Submodule.add_mem _ ((hI' _).1 hi) ((hI' _).1 hj)
  · show L.incl (s * i) ∈ I
    rw [map_mul, hI']
    have := Submodule.smul_mem _ (⟨L.incl s, hs⟩ : R) ((hI' _).1 hi)
    simpa [Subalgebra.smul_def] using this

theorem FunctionFieldForm.isIdealDefinedOver_inter (hS : ExistsFreeBasisStartingWithOne.{u}) (hL : LinearDisjointSymm.{u}) (R : Subalgebra g.vE.integer K) (hP : IsPointDefinedOver L R)
    {I J : Set K} (hI : IsIdealDefinedOver L R I) (hJ : IsIdealDefinedOver L R J) : IsIdealDefinedOver L R (I ∩ J) := by
  have hO : L.subfieldIntegers ⊆ L.comapSubalgebra R := by
    rintro y ⟨x, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨x, hle⟩ : g.vE.integer)
  have hXI := L.isSubmoduleSet_comapSet R hI
  have hXJ := L.isSubmoduleSet_comapSet R hJ
  refine Set.Subset.antisymm (fun x ⟨hx1, hx2⟩ => ?_) (fun x hx => ⟨?_, ?_⟩)
  · rw [hI] at hx1
    rw [hJ] at hx2
    obtain ⟨b1, hb1, hb10, hb1i, h1⟩ := L.exists_denominator_isIntegralCombination R hP hXI hx1
    obtain ⟨b2, hb2, hb20, hb2i, h2⟩ := L.exists_denominator_isIntegralCombination R hP hXJ hx2
    have k1 : L.IsIntegralCombination (L.comapSet I) (x * b1 * b2) := by rw [mul_comm]; exact L.isIntegralCombination_mul _ hXI.2.2 h1 hb2
    have k2 : L.IsIntegralCombination (L.comapSet J) (x * b1 * b2) := by
      rw [mul_assoc, mul_comm b1, ← mul_assoc, mul_comm]; exact L.isIntegralCombination_mul _ hXJ.2.2 h2 hb1
    have k := L.mem_span_of_isIntegralCombination R (L.isIntegralCombination_inter hS hL _ hO hXI hXJ k1 k2)
    have : x = (b1⁻¹ * b2⁻¹) * (x * b1 * b2) := by field_simp
    show x ∈ (Submodule.span R (L.incl '' (L.comapSet I ∩ L.comapSet J)) : Set K)
    rw [this]
    have := Submodule.smul_mem _ (⟨b1⁻¹ * b2⁻¹, R.mul_mem hb1i hb2i⟩ : R) k
    simpa [Subalgebra.smul_def] using this
  · rw [hI]; exact Submodule.span_mono (Set.image_mono (by intro y hy; exact hy.1)) hx
  · rw [hJ]; exact Submodule.span_mono (Set.image_mono (by intro y hy; exact hy.2)) hx
end

end Desingularization.SemistableReduction.LevelSubrings
