import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfLogRegular
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_spanIn_of_le {B R : Subalgebra k K} (h : B ≤ R) (T : Set K) : spanIn B T ⊆ spanIn R T := by
  intro x hx
  unfold spanIn at *
  rw [SetLike.mem_coe] at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R) • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun x hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem isUnitIn_of_isUnitIn_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) : IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem hy hi

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_away_forall_mem_spanIn (hB : ChartAxioms k) {B R : Subalgebra k K} (hR : R ∈ spec B) {T : Set K} {x : K}
    (hx : x ∈ spanIn R T) : ∃ b ∈ B, IsUnitIn R b ∧ ∀ R' ∈ spec (away B b), x ∈ spanIn R' T := by
  have hLoc := (hB.spec_iff.1 hR).2
  obtain ⟨b, hbB, hbu, hbx⟩ := (hB.span_loc hLoc).1 hx
  refine ⟨b, hbB, hbu, fun R' hR' => ?_⟩
  have hle : away B b ≤ R' := (hB.spec_iff.1 hR').2.1
  have hB' : B ≤ R' := le_trans (le_away B b) hle
  have hbinv : b⁻¹ ∈ R' := hle (inv_mem_away B b)
  have h1 := spanIn_subset_spanIn_of_le hB' T hbx
  have e : x = b⁻¹ * (b * x) := by field_simp [hbu.2.1]
  rw [e]
  unfold spanIn at h1 ⊢
  rw [SetLike.mem_coe] at h1 ⊢
  have e2 : b⁻¹ * (b * x) = (⟨b⁻¹, hbinv⟩ : R') • (b * x) := rfl
  rw [e2]
  exact Submodule.smul_mem _ _ h1

theorem exists_away_forall_of_finset (hB : ChartAxioms k) {B R : Subalgebra k K} (hBc : IsNormalAffineChart B) {ι : Type*} (s : Finset ι)
    (P : ι → Subalgebra k K → Prop) (h : ∀ i ∈ s, ∃ b ∈ B, IsUnitIn R b ∧ ∀ R' ∈ spec (away B b), P i R') :
    ∃ f ∈ B, IsUnitIn R f ∧ ∀ R' ∈ spec (away B f), ∀ i ∈ s, P i R' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, B.one_mem, isUnitIn_one R, fun _ _ i hi => by simp at hi⟩
  | insert i s hi ih =>
    obtain ⟨f, hfB, hfu, hf⟩ := ih (fun l hl => h l (Finset.mem_insert_of_mem hl))
    obtain ⟨b, hbB, hbu, hb⟩ := h i (Finset.mem_insert_self i s)
    refine ⟨f * b, B.mul_mem hfB hbB, isUnitIn_mul hfu hbu, fun R' hR' l hl => ?_⟩
    have hfb0 : f * b ≠ 0 := mul_ne_zero hfu.2.1 hbu.2.1
    rw [(hB.away_chart hBc (B.mul_mem hfB hbB) hfb0).2] at hR'
    obtain ⟨hR'B, hu⟩ := hR'
    have hBR' : B ≤ R' := (hB.spec_iff.1 hR'B).2.1
    rcases Finset.mem_insert.1 hl with rfl | hl
    · apply hb
      rw [(hB.away_chart hBc hbB hbu.2.1).2]
      exact ⟨hR'B, isUnitIn_of_isUnitIn_mul_left (hBR' hbB) (hBR' hfB) (by rw [mul_comm]; exact hu)⟩
    · apply hf R' _ l hl
      rw [(hB.away_chart hBc hfB hfu.2.1).2]
      exact ⟨hR'B, isUnitIn_of_isUnitIn_mul_left (hBR' hfB) (hBR' hbB) hu⟩

theorem exists_away_forall_eq_spanIn_singleton (hB : ChartAxioms k) {π : IdealSheaf k K} {B R : Subalgebra k K} {S : Set K} (hBc : IsNormalAffineChart B)
    (hR : R ∈ spec B) (hS : S.Finite) (hgen : IsGeneratedOn B π S) {g : K} (hg : π R = spanIn R {g}) :
    ∃ f ∈ B, IsUnitIn R f ∧ ∀ R' ∈ spec (away B f), π R' = spanIn R' {g} := by
  classical
  have hπR := hgen.2 R hR
  have hxs : ∀ x ∈ hS.toFinset, ∃ b ∈ B, IsUnitIn R b ∧ ∀ R' ∈ spec (away B b), x ∈ spanIn R' {g} := by
    intro x hx
    apply exists_away_forall_mem_spanIn hB hR
    rw [← hg, hπR]
    exact Submodule.subset_span ((Set.Finite.mem_toFinset hS).1 hx)
  obtain ⟨f₁, hf₁B, hf₁u, hf₁⟩ := exists_away_forall_of_finset hB hBc hS.toFinset (fun x R' => x ∈ spanIn R' {g}) hxs
  have hgR : g ∈ spanIn R S := by
    rw [← hπR, hg]
    exact Submodule.subset_span rfl
  obtain ⟨b, hbB, hbu, hb⟩ := exists_away_forall_mem_spanIn hB hR hgR
  obtain ⟨f, hfB, hfu, hf⟩ := exists_away_forall_of_finset hB hBc ({0, 1} : Finset ℕ)
    (fun i R' => if i = 0 then (∀ x ∈ hS.toFinset, x ∈ spanIn R' {g}) else g ∈ spanIn R' S)
    (by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨f₁, hf₁B, hf₁u, fun R' h => by simpa using hf₁ R' h⟩
      · rw [Finset.mem_singleton.1 hi]
        exact ⟨b, hbB, hbu, fun R' h => by simpa using hb R' h⟩)
  refine ⟨f, hfB, hfu, fun R' hR' => ?_⟩
  have h0 := hf R' hR' 0 (by simp)
  have h1 := hf R' hR' 1 (by simp)
  simp only [if_true] at h0
  simp only [one_ne_zero, if_false] at h1
  have hR'B : R' ∈ spec B := by
    rw [(hB.away_chart hBc hfB hfu.2.1).2] at hR'
    exact hR'.1
  rw [hgen.2 R' hR'B]
  unfold spanIn at h0 h1 ⊢
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact h0 x ((Set.Finite.mem_toFinset hS).2 hx)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact h1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
