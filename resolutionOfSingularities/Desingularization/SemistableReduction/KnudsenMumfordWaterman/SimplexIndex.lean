import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

theorem mem_spanLattice {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) (c : ℕ) (S : Finset (RatVec (r i)))
    (p : RatVec (r i)) : p ∈ X.spanLattice i c S ↔ p ∈ X.lattice i c ∧ p ∈ ratSpan S := Iff.rfl

theorem abs_apply_le_sum_of_mem_halfOpenBox {r : ℕ} (S : Finset (RatVec r)) (q : RatVec r) (hq : q ∈ halfOpenBox S) (k : Fin r) :
    |q k| ≤ ∑ v ∈ S, |v k| := by
  obtain ⟨a, ha, rfl⟩ := hq
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  have h0 := (ha v).1
  have h1 := (ha v).2
  rw [abs_of_nonneg h0]
  nlinarith [abs_nonneg (v k)]

theorem finite_isIntegral_mem_halfOpenBox {r : ℕ} (S : Finset (RatVec r)) :
    {q : RatVec r | IsIntegral q ∧ q ∈ halfOpenBox S}.Finite := by
  set M : Fin r → ℤ := fun k => ⌈∑ v ∈ S, |v k|⌉ with hM
  refine ((Fintype.piFinset fun k => Finset.Icc (-M k) (M k)).image
    (fun z : Fin r → ℤ => fun k => (z k : ℚ))).finite_toSet.subset ?_
  rintro q ⟨hi, hb⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun k => (hi k).choose, fun k => ?_, funext fun k => (hi k).choose_spec.symm⟩
  have h := abs_apply_le_sum_of_mem_halfOpenBox S q hb k
  rw [(hi k).choose_spec] at h
  have h2 : |((hi k).choose : ℚ)| ≤ (M k : ℚ) := h.trans (Int.le_ceil _)
  rw [abs_le] at h2
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

theorem intSpan_le_spanLattice {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) (c : ℕ) (S : Finset (RatVec (r i)))
    (hS : ∀ a ∈ S, IsIntegral a ∧ ∃ k : ℤ, X.l i a = c * k) : intSpan S ≤ X.spanLattice i c S := by
  rw [AddSubgroup.closure_le]
  intro a ha
  exact ⟨⟨(hS a ha).1, (hS a ha).2⟩, Submodule.subset_span ha⟩

theorem exists_intSpan_sub_mem_halfOpenBox {r : ℕ} (S : Finset (RatVec r)) (x : RatVec r) (hx : x ∈ ratSpan S) :
    ∃ z ∈ intSpan S, x - z ∈ halfOpenBox S := by
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hx
  refine ⟨∑ a ∈ S, ((⌊f a⌋ : ℤ) : ℚ) • a, ?_, ?_⟩
  · refine AddSubgroup.sum_mem _ fun a ha => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ha) _
  · refine ⟨fun v => Int.fract (f v), fun v => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [← hf, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_smul, Int.self_sub_floor]

theorem index_ne_zero {n : ℕ} {r : Fin n → ℕ} (X : RationalConeComplex n r) (i : Fin n) (c : ℕ) (S : Finset (RatVec (r i)))
    (hS : ∀ a ∈ S, IsIntegral a ∧ ∃ k : ℤ, X.l i a = c * k) : X.index i c S ≠ 0 := by
  have hle := intSpan_le_spanLattice X i c S hS
  unfold RationalConeComplex.index AddSubgroup.relIndex
  let K := X.spanLattice i c S
  let D := {x : K // (x : RatVec (r i)) ∈ halfOpenBox S}
  have : Finite {q : RatVec (r i) | IsIntegral q ∧ q ∈ halfOpenBox S} := (finite_isIntegral_mem_halfOpenBox S).to_subtype
  have : Finite D := Finite.of_injective
    (fun x : D => (⟨x.1.1, x.1.2.1.1, x.2⟩ : {q : RatVec (r i) | IsIntegral q ∧ q ∈ halfOpenBox S}))
    (by
      intro x y h
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h'))
  have : Finite (K ⧸ (intSpan S).addSubgroupOf K) := by
    refine Finite.of_surjective (fun x : D => (QuotientAddGroup.mk x.1 : K ⧸ (intSpan S).addSubgroupOf K)) ?_
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨z, hz, hb⟩ := exists_intSpan_sub_mem_halfOpenBox S x.1 x.2.2
      have hq : x.1 - z ∈ K := K.sub_mem x.2 (hle hz)
      refine ⟨⟨⟨x.1 - z, hq⟩, hb⟩, ?_⟩
      simp only
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using hz
  exact AddSubgroup.index_ne_zero_of_finite

end Desingularization.SemistableReduction.RationalConeComplexes.ConeRefinement

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem simplexIndexNeZero : SimplexIndexNeZero := by
  intro n r X s _ hs _ i S hS
  apply ConeRefinement.index_ne_zero
  intro a ha
  obtain ⟨h1, -, h3⟩ := hs.mem i a (hS.1 ha)
  exact ⟨h1, 1, by rw [h3]; simp⟩

end Desingularization.SemistableReduction.RationalConeComplexes
