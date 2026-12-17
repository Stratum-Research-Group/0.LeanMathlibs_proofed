import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MulSumPowIdealCoherence
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def comapSpan (R : Subalgebra k K) (J : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R J)

lemma mem_comapSpan_iff {R : Subalgebra k K} {J : Set K} (x : R) : x ∈ comapSpan R J ↔ (x : K) ∈ spanIn R J := Iff.rfl

lemma mem_radicalIn_iff {R : Subalgebra k K} {J : Set K} {f : K} :
    f ∈ radicalIn R J ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (comapSpan R J).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, (mem_comapSpan_iff _).2 (by simpa using hn)⟩
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by simpa [mem_comapSpan_iff] using hn⟩

lemma spanIn_subset_radicalIn {R : Subalgebra k K} {S J : Set K} (h : S ⊆ radicalIn R J) : spanIn R S ⊆ radicalIn R J := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact mem_radicalIn_iff.2 ⟨zero_mem _, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    obtain ⟨hy1, hy2⟩ := mem_radicalIn_iff.1 hy
    exact mem_radicalIn_iff.2 ⟨add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩
  | smul a x _ hx =>
    obtain ⟨hx1, hx2⟩ := mem_radicalIn_iff.1 hx
    refine mem_radicalIn_iff.2 ⟨?_, ?_⟩
    · rw [Subalgebra.smul_def]; exact mul_mem a.2 hx1
    · have := Ideal.mul_mem_left _ a hx2
      convert this using 1

lemma spanIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : R') hx
    convert this using 1

lemma radicalIn_subset_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_of_le h hn⟩

lemma subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

lemma radicalIn_subset_of_subset {R : Subalgebra k K} {I J : Set K} (h : I ⊆ radicalIn R J) : radicalIn R I ⊆ radicalIn R J := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨_, m, hm⟩ := spanIn_subset_radicalIn h hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

lemma radicalIn_spanIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : radicalIn R (spanIn R S) = radicalIn R S :=
  Set.Subset.antisymm (radicalIn_subset_of_subset (spanIn_subset_radicalIn (subset_radicalIn h))) (radicalIn_mono Submodule.subset_span)

lemma spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · have : spanIn R S ⊆ spanIn R' S := spanIn_subset_of_le h
    intro x hx
    have := Submodule.span_mono (R := R') this hx
    unfold spanIn at this ⊢
    rwa [Submodule.span_eq] at this
  · exact Submodule.span_mono Submodule.subset_span

def RadicalEquality.ofRadicalEq {R : Subalgebra k K} {π₁ π₂ : Set K} (C : LogCoordinates R π₁) (h : radicalIn R π₁ = radicalIn R π₂) :
    LogCoordinates R π₂ :=
  { C with bdry := C.bdry.imp fun _ ⟨ha, hb, hr⟩ => ⟨ha, hb, h.symm.trans hr⟩ }

theorem isMonomialIdeal_of_eq_spanIn {π J : IdealSheaf k K} {R : Subalgebra k K} {S : Set K} (hJ : J R = spanIn R S)
    (hS : S ⊆ monomials π R) : IsMonomialIdeal π J R := by
  have hSJ : S ⊆ J R := by rw [hJ]; exact Submodule.subset_span
  unfold IsMonomialIdeal
  apply Set.Subset.antisymm
  · intro f hf
    rw [hJ] at hf
    exact Submodule.span_mono (fun x hx => Set.mem_inter (hSJ hx) (hS hx)) hf
  · intro f hf
    rw [hJ]
    refine Submodule.span_le.2 (fun x hx => ?_) hf
    have := hx.1
    rw [hJ] at this
    exact this

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {g : K} (h : (1 : K) ∈ spanIn R {g}) (hg : g ∈ R) :
    IsUnitIn R g := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  simp only [Subalgebra.smul_def, smul_eq_mul] at ha
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at ha; exact zero_ne_one ha
  refine ⟨hg, hg0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha]; exact a.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
