import Mathlib

open Module Submodule Set

namespace Foliation.Algebra

section Generic

variable (F : Type*) {M : Type*} [Field F] [AddCommGroup M] [Module F M]

def iterateSpan (D : M → M) (v : M) : Submodule F M := span F (range fun i : ℕ => D^[i] v)

variable {F}

def iterateFamily (D : M → M) (v : M) (j : ℕ) : Fin j → M := fun i => D^[(i : ℕ)] v

variable {δ : F → F} {D : M → M}

theorem diffModule_map_zero (hadd : ∀ x y, D (x + y) = D x + D y) : D 0 = 0 := by
  have h := hadd 0 0
  simpa using h

theorem diffModule_map_mem_span_of_stable (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m)
    (s : Set M) (hs : ∀ x ∈ s, D x ∈ span F s) : ∀ x ∈ span F s, D x ∈ span F s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hs x h
  | zero => rw [diffModule_map_zero hadd]; exact ZeroMemClass.zero_mem _
  | add x y _ _ hx hy => rw [hadd]; exact AddMemClass.add_mem hx hy
  | smul a x hx' ih => rw [hL]; exact AddMemClass.add_mem (smul_mem _ _ hx') (smul_mem _ _ ih)

theorem iterate_mem_of_mapsTo_submodule {P : Submodule F M} (hP : ∀ x ∈ P, D x ∈ P) {x : M} (hx : x ∈ P) :
    ∀ i : ℕ, D^[i] x ∈ P := by
  intro i
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact hP _ ih

theorem iterateSpan_stable (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m) (v : M) :
    ∀ x ∈ iterateSpan F D v, D x ∈ iterateSpan F D v := by
  apply diffModule_map_mem_span_of_stable hadd hL
  rintro _ ⟨i, rfl⟩
  apply subset_span
  exact ⟨i + 1, by simp [Function.iterate_succ_apply']⟩

theorem iterateSpan_le {P : Submodule F M} (hP : ∀ x ∈ P, D x ∈ P) {v : M} (hv : v ∈ P) :
    iterateSpan F D v ≤ P := by
  rw [iterateSpan, span_le]
  rintro _ ⟨i, rfl⟩
  exact iterate_mem_of_mapsTo_submodule hP hv i

theorem iterateFamily_succ (v : M) (j : ℕ) :
    iterateFamily D v (j + 1) = Fin.snoc (α := fun _ => M) (iterateFamily D v j) (D^[j] v) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [iterateFamily]
  · simp [iterateFamily]

theorem exists_basis_iterateSpan [FiniteDimensional F M] (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m) (v : M) :
    ∃ j, LinearIndependent F (iterateFamily D v j) ∧ span F (range (iterateFamily D v j)) = iterateSpan F D v := by
  classical
  have hbound : ∀ j, LinearIndependent F (iterateFamily D v j) → j ≤ Module.finrank F M := by
    intro j h
    simpa using h.fintype_card_le_finrank
  set j := Nat.findGreatest (fun j => LinearIndependent F (iterateFamily D v j)) (Module.finrank F M) with hjdef
  have hLI : LinearIndependent F (iterateFamily D v j) :=
    Nat.findGreatest_spec (P := fun j => LinearIndependent F (iterateFamily D v j)) (Nat.zero_le _)
      (linearIndependent_empty_type)
  have hnot : ¬ LinearIndependent F (iterateFamily D v (j + 1)) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (hbound _ h) h
  set Q := span F (range (iterateFamily D v j))
  have hmem : D^[j] v ∈ Q := by
    rw [iterateFamily_succ, linearIndependent_finSnoc] at hnot
    by_contra h'
    exact hnot ⟨hLI, h'⟩
  have hsucc : ∀ i : Fin j, D^[(i : ℕ) + 1] v ∈ Q := by
    intro i
    by_cases h : (i : ℕ) + 1 < j
    · exact subset_span ⟨⟨_, h⟩, rfl⟩
    · have : (i : ℕ) + 1 = j := by omega
      rw [this]; exact hmem
  have hstab : ∀ x ∈ Q, D x ∈ Q := by
    apply diffModule_map_mem_span_of_stable hadd hL
    rintro _ ⟨i, rfl⟩
    have := hsucc i
    simpa [iterateFamily, Function.iterate_succ_apply'] using this
  have hall : ∀ i : ℕ, D^[i] v ∈ Q := by
    intro i
    by_cases h : i < j
    · exact subset_span ⟨⟨i, h⟩, rfl⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      induction r with
      | zero => simpa using hmem
      | succ r ih =>
        rw [← add_assoc, Function.iterate_succ_apply']
        exact hstab _ (ih (by omega))
  refine ⟨j, hLI, le_antisymm ?_ ?_⟩
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨i, rfl⟩
  · rw [iterateSpan, span_le]
    rintro _ ⟨i, rfl⟩
    exact hall i

theorem finrank_iterateSpan {j : ℕ} {v : M} (hLI : LinearIndependent F (iterateFamily D v j))
    (hspan : span F (range (iterateFamily D v j)) = iterateSpan F D v) : Module.finrank F (iterateSpan F D v) = j := by
  rw [← hspan, finrank_span_eq_card hLI, Fintype.card_fin]

theorem iterate_mem_span_iterateFamily_of_finrank_le [FiniteDimensional F M] (hadd : ∀ x y, D (x + y) = D x + D y)
    (hL : ∀ (g : F) (m : M), D (g • m) = δ g • m + g • D m) (v : M) (k : ℕ)
    (hk : Module.finrank F (iterateSpan F D v) ≤ k) : D^[k] v ∈ span F (range (iterateFamily D v k)) := by
  obtain ⟨j, hLI, hspan⟩ := exists_basis_iterateSpan hadd hL v
  have hjk : j ≤ k := finrank_iterateSpan hLI hspan ▸ hk
  have h1 : D^[k] v ∈ span F (range (iterateFamily D v j)) := by
    rw [hspan]; exact subset_span ⟨k, rfl⟩
  refine span_mono ?_ h1
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castLE hjk i, rfl⟩

end Generic

section Perturb

variable {F : Type*} {M : Type*} [Field F] [AddCommGroup M] [Module F M]

def finLinearCombination {m : ℕ} (A : Fin m → M) : (Fin m → F) →ₗ[F] M where
  toFun g := ∑ i, g i • A i
  map_add' g h := by simp [_root_.add_smul, Finset.sum_add_distrib]
  map_smul' c g := by simp [Finset.smul_sum, smul_smul]

theorem finite_setOf_not_linearIndependent_add_smul {m : ℕ} (A B : Fin m → M) (hA : LinearIndependent F A) :
    {x : F | ¬ LinearIndependent F (A + x • B)}.Finite := by
  classical
  have hker : LinearMap.ker (finLinearCombination (F := F) A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    funext i
    exact Fintype.linearIndependent_iff.mp hA g hg i
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  set E : Module.End F (Fin m → F) := S ∘ₗ finLinearCombination B
  have hfin := E.finite_hasEigenvalue
  have hinj : InjOn (fun x : F => -x⁻¹) ((fun x : F => -x⁻¹) ⁻¹' {μ | E.HasEigenvalue μ}) := by
    intro a _ b _ h
    simpa using h
  refine (hfin.preimage hinj).subset ?_
  intro x hx
  simp only [mem_ofPred_eq, mem_preimage] at hx ⊢
  rw [Fintype.linearIndependent_iff] at hx
  push Not at hx
  obtain ⟨g, hg, i, hi⟩ := hx
  have h1 : finLinearCombination A g + x • finLinearCombination B g = 0 := by
    simpa [finLinearCombination, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm x] using hg
  have hSA : S (finLinearCombination A g) = g := by
    have := LinearMap.congr_fun hS g
    simpa using this
  have h2 : g + x • E g = 0 := by
    have := congrArg S h1
    simpa [E, map_add, _root_.map_smul, hSA] using this
  have hg0 : g ≠ 0 := fun h => hi (by simp [h])
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h2
    exact hg0 h2
  have hE : E g = (-x⁻¹) • g := by
    have h3 : x • E g = -g := eq_neg_of_add_eq_zero_right h2
    calc E g = x⁻¹ • (x • E g) := by rw [smul_smul, inv_mul_cancel₀ hx0, _root_.one_smul]
      _ = (-x⁻¹) • g := by rw [h3, _root_.smul_neg, _root_.neg_smul]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hE, hg0⟩

end Perturb

end Foliation.Algebra
