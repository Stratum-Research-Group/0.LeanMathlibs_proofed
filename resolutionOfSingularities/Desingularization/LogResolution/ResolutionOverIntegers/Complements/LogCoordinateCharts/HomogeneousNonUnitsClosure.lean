import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousDecompositionNonUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ} (G : TorusGrading k K n)

theorem prod_mem_piece_sum (s : Finset (Fin n → ℤ)) (t : (Fin n → ℤ) → K) (e : (Fin n → ℤ) → (Fin n → ℤ))
    (h : ∀ l ∈ s, t l ∈ G.pc (e l)) : ∏ l ∈ s, t l ∈ G.pc (∑ l ∈ s, e l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)))

theorem exists_homogeneous_decomposition_nonUnitsIn_of_mem_closure {η : Subalgebra k K} {f : K} (hm : nonUnitsIn η = spanIn η {f}) {A : Set K} {x : K}
    (hx : x ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ nonUnitsIn η ∧ ∃ l, x ∈ G.pc l}) :
    ∃ w : (Fin n → ℤ) →₀ K, (∀ d, w d ∈ G.pc d ∧ w d ∈ nonUnitsIn η) ∧ w.sum (fun _ x => x) = x := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨_, hxN, l, hxl⟩ := hx
    refine ⟨Finsupp.single l x, fun d => ?_, by simp [Finsupp.sum_single_index]⟩
    by_cases hd : d = l
    · subst hd; simpa using ⟨hxl, hxN⟩
    · rw [Finsupp.single_apply, if_neg (Ne.symm hd)]
      exact ⟨Submodule.zero_mem _, zero_mem_nonUnitsIn⟩
  | zero => exact ⟨0, fun d => ⟨Submodule.zero_mem _, zero_mem_nonUnitsIn⟩, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w1, hw1, rfl⟩ := hx
    obtain ⟨w2, hw2, rfl⟩ := hy
    refine ⟨w1 + w2, fun d => ?_, ?_⟩
    · rw [Finsupp.add_apply]
      exact ⟨Submodule.add_mem _ (hw1 d).1 (hw2 d).1, add_mem_nonUnitsIn hm (hw1 d).2 (hw2 d).2⟩
    · exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem mem_nonUnitsIn_of_sum_mem_nonUnitsIn {η A : Subalgebra k K} {f : K} (hm : nonUnitsIn η = spanIn η {f}) (hA : IsLocalizationOf A η) (hInv : G.IsHomogeneous A)
    (hhom : ∀ a ∈ A, a ∈ nonUnitsIn η → a ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ nonUnitsIn η ∧ ∃ l, x ∈ G.pc l})
    (s : Finset (Fin n → ℤ)) (b : (Fin n → ℤ) → K) (hb : ∀ l ∈ s, b l ∈ η ∧ b l ∈ G.pc l)
    (hsum : ∑ l ∈ s, b l ∈ nonUnitsIn η) : ∀ l ∈ s, b l ∈ nonUnitsIn η := by
  classical
  have hd : ∀ l ∈ s, ∃ t e, t ∈ A ∧ t ∈ G.pc e ∧ IsUnitIn η t ∧ b l * t ∈ A := by
    intro l hl
    obtain ⟨t, htA, ⟨e, he⟩, hu, hbt⟩ := exists_homogeneous_unit_denominator G hm hA hInv (hb l hl).1 (hb l hl).2
    exact ⟨t, e, htA, he, hu, hbt⟩
  choose! t e htA hte htu hbt using hd
  set S := ∏ l ∈ s, t l with hSdef
  set σ := ∑ l ∈ s, e l
  have hSpc : S ∈ G.pc σ := prod_mem_piece_sum G s t e hte
  have hSu : IsUnitIn η S :=
    Finset.prod_induction _ (IsUnitIn η) (fun _ _ => isUnitIn_mul) ⟨η.one_mem, one_ne_zero, by simp⟩ htu
  have hcA : ∀ l ∈ s, b l * S ∈ A := by
    intro l hl
    rw [hSdef, ← Finset.mul_prod_erase s t hl, ← mul_assoc]
    exact A.mul_mem (hbt l hl) (Subalgebra.prod_mem _ (fun i hi => htA i (Finset.mem_of_mem_erase hi)))
  have hcpc : ∀ l ∈ s, b l * S ∈ G.pc (l + σ) := fun l hl => G.mul _ _ _ _ (hb l hl).2 hSpc
  have hS1 : ∑ l ∈ s, b l * S = S * ∑ l ∈ s, b l := by rw [← Finset.sum_mul, mul_comm]
  have hSN : ∑ l ∈ s, b l * S ∈ nonUnitsIn η := by rw [hS1]; exact mul_mem_nonUnitsIn hm hSu.1 hsum
  have hSA2 : ∑ l ∈ s, b l * S ∈ A := Subalgebra.sum_mem _ hcA
  obtain ⟨w, hw, hwsum⟩ := exists_homogeneous_decomposition_nonUnitsIn_of_mem_closure G hm (hhom _ hSA2 hSN)
  have key := eq_apply_add_of_sum_eq_sum G σ (s := s) (c := fun l => b l * S) hcpc w (fun d => (hw d).1) hwsum.symm
  intro l hl
  have hcl : b l * S ∈ nonUnitsIn η := by rw [key l hl]; exact (hw _).2
  have := mul_mem_nonUnitsIn hm hSu.2.2 hcl
  rwa [mul_comm (b l) S, inv_mul_cancel_left₀ hSu.2.1] at this

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
