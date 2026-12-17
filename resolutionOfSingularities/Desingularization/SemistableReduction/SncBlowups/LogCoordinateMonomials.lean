import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def unitMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem monomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem monomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem monomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  classical
  simp only [unitMonomial]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem monomial_const_one_eq_prod {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e (fun _ => 1) = ∏ i, (e i : K) := by
  simp [unitMonomial]

theorem monomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => simp [monomial_zero]
  | succ n ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x y : K} : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ a ∈ R, x = a * y := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

theorem radical_subset_of_mem_spanIn {R : Subalgebra k K} {x y : K} (h : x ∈ Desingularization.LogRegularModels.spanIn R {y}) : Desingularization.LogRegularModels.radical R {x} ⊆ Desingularization.LogRegularModels.radical R {y} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton_iff.1 h
  obtain ⟨b, hb, hb'⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_spanIn_singleton_iff.2 ⟨b * a, R.mul_mem hb ha, by rw [hb']; ring⟩

theorem radical_subset_of_pow_mem_spanIn {R : Subalgebra k K} {x y : K} (N : ℕ) (hy : y ∈ R) (h : y ^ N ∈ Desingularization.LogRegularModels.spanIn R {x}) :
    Desingularization.LogRegularModels.radical R {y} ⊆ Desingularization.LogRegularModels.radical R {x} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n * N, ?_⟩
  obtain ⟨a, ha, ha'⟩ := mem_spanIn_singleton_iff.1 h
  obtain ⟨b, hb, hb'⟩ := mem_spanIn_singleton_iff.1 hn
  exact mem_spanIn_singleton_iff.2 ⟨b ^ N * a, R.mul_mem (R.pow_mem hb N) ha, by rw [pow_mul, hb', mul_pow, ha']; ring⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_mem_nonunits {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : unitMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem y_mem_nonunits {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (l : Fin C.c) : C.y l ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)

theorem monomial_mem_of_nonneg {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) {a : Fin C.r → ℤ}
    (ha : ∀ i, 0 ≤ a i) : unitMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [monomial_zero]; exact R.one_mem
  · exact (monomial_mem_nonunits C ((hC a).2 ha) h0).1

theorem single_one_nonneg {r : ℕ} (i : Fin r) : ∀ j, (0 : ℤ) ≤ Pi.single (M := fun _ => ℤ) i 1 j := by
  classical
  intro j; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem e_mem_nonunits {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) (i : Fin C.r) :
    (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [← monomial_single]
  refine monomial_mem_nonunits C ((hC _).2 (single_one_nonneg i)) ?_
  intro h
  have := congrFun h i
  simp at this

theorem W_mem {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (l : Fin C.d) : C.W l ∈ R := by
  have := (C.res.1 (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)).1
  simpa using this

theorem nonunits_eq_spanIn {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) :
    Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y) := by
  classical
  have hsub : Set.range (fun i => (C.e i : K)) ∪ Set.range C.y ⊆ Desingularization.LogRegularModels.nonUnits R := by
    rintro f (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact e_mem_nonunits C hC i
    · exact y_mem_nonunits C l
  apply Set.Subset.antisymm
  · rw [C.maxl]
    apply Submodule.span_le.2
    rintro f (⟨a, ha, h0, rfl⟩ | ⟨l, rfl⟩)
    · have hnn := (hC a).1 ha
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h; push_neg at h; exact h0 (funext h)
      have hpos : 1 ≤ a i := lt_of_le_of_ne (hnn i) (Ne.symm hi)
      have hsplit : a = Pi.single i 1 + (a - Pi.single i 1) := by abel
      have hnn' : ∀ j, 0 ≤ (a - Pi.single i 1 : Fin C.r → ℤ) j := by
        intro j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj, hnn j]
      have hm := monomial_mem_of_nonneg C hC hnn'
      show unitMonomial C.e a ∈ _
      rw [hsplit, monomial_add, monomial_single, mul_comm]
      have : (⟨_, hm⟩ : R) • (C.e i : K) ∈ Submodule.span R (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      simpa [Subalgebra.smul_def] using this
    · exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  · have h2 : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R _ := C.maxl
    intro f hf
    rw [h2]
    refine (Submodule.span_le.2 ?_) hf
    intro g hg
    have := hsub hg
    rw [h2] at this
    exact this

theorem one_le_of_forall_nsmul_sub_mem {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) {a₀ : Fin C.r → ℤ}
    (h : ∀ a ∈ C.Q, ∃ n : ℕ, n • a₀ - a ∈ C.Q) (i : Fin C.r) : 1 ≤ a₀ i := by
  obtain ⟨n, hn⟩ := h _ ((hC _).2 (single_one_nonneg i))
  have := (hC _).1 hn i
  simp at this
  by_contra hc; push_neg at hc
  have : (n : ℤ) * a₀ i ≤ 0 := by
    rcases le_or_gt (a₀ i) 0 with h1 | h1
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    · omega
  linarith

theorem radical_eq_radical_prod {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) :
    Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, (C.e i : K)} := by
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := C.bdry
  have hpos := one_le_of_forall_nsmul_sub_mem C hC hgen
  rw [hrad]
  change Desingularization.LogRegularModels.radical R {unitMonomial C.e a₀} = _
  rw [← monomial_const_one_eq_prod]
  have hone : ∀ i, (0 : ℤ) ≤ (fun _ : Fin C.r => (1 : ℤ)) i := fun _ => zero_le_one
  apply Set.Subset.antisymm
  · apply radical_subset_of_mem_spanIn
    have hnn : ∀ j, 0 ≤ (a₀ - fun _ => 1 : Fin C.r → ℤ) j := fun j => by simp; linarith [hpos j]
    refine mem_spanIn_singleton_iff.2 ⟨_, monomial_mem_of_nonneg C hC hnn, ?_⟩
    rw [← monomial_add]; congr 1; abel
  · let N : ℕ := ∑ i, (a₀ i).toNat
    have hN : ∀ i, a₀ i ≤ N := by
      intro i
      have h1 : (a₀ i).toNat ≤ N := Finset.single_le_sum (f := fun i => (a₀ i).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      have h2 := Int.self_le_toNat (a₀ i)
      omega
    refine radical_subset_of_pow_mem_spanIn N (monomial_mem_of_nonneg C hC hone) ?_
    have hnn : ∀ j, 0 ≤ ((N • fun _ => (1 : ℤ)) - a₀ : Fin C.r → ℤ) j := fun j => by simp; linarith [hN j]
    refine mem_spanIn_singleton_iff.2 ⟨_, monomial_mem_of_nonneg C hC hnn, ?_⟩
    rw [← monomial_nsmul, ← monomial_add]; congr 1; abel

theorem coords_mem_and_nonunits_eq_and_radical_eq {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) :
    (∀ i, (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R) ∧ (∀ l, C.y l ∈ Desingularization.LogRegularModels.nonUnits R) ∧ (∀ l, C.W l ∈ R) ∧
    Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y) ∧
    Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, (C.e i : K)} :=
  ⟨e_mem_nonunits C hC, y_mem_nonunits C, W_mem C, nonunits_eq_spanIn C hC, radical_eq_radical_prod C hC⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  refine Algebra.subset_adjoin ?_
  exact ((subalgebraSpectrumProperties k).normal_val).2 (fun O _ hAO => hAO hx)

theorem normalization_le {A R : Subalgebra k K} (hAR : A ≤ R) (hR : IsNormal R) : Desingularization.LogRegularModels.normalization A ≤ R := by
  refine Algebra.adjoin_le ?_
  intro x hx
  apply hR
  exact ((subalgebraSpectrumProperties k).normal_val).2 (fun O hO hRO => ((subalgebraSpectrumProperties k).normal_val).1 hx O hO (hAR.trans hRO))

theorem isPt_of_essPt_of_normal [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hE : IsEssentiallyFiniteType R) (hR : IsNormal R) : IsPoint R := by
  obtain ⟨A, hfg, hfr, hRA⟩ := hE
  have hB := subalgebraSpectrumProperties k
  obtain ⟨hloc, hAR, hfrac⟩ := (hB.spec_iff).1 hRA
  refine ⟨Desingularization.LogRegularModels.normalization A, (normalizationFinite k hfg hfr).1, (hB.spec_iff).2 ⟨hloc, normalization_le hAR hR, ?_⟩⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hfrac x hx
  exact ⟨a, le_normalization A ha, b, le_normalization A hb, hu, rfl⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
