import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionals
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.SaturationSubmonoid
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones

variable {r : ℕ}

theorem mul_nsmul_add_mem_of_nsmul_mem {G : AddSubmonoid (Fin r → ℤ)} {a b : Fin r → ℤ} {n m : ℕ}
    (ha : n • a ∈ G) (hb : m • b ∈ G) : (n * m) • (a + b) ∈ G := by
  rw [smul_add]
  refine G.add_mem ?_ ?_
  · rw [mul_comm n m, mul_smul]; exact G.nsmul_mem ha m
  · rw [mul_smul]; exact G.nsmul_mem hb n

def saturationAddSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) : AddSubmonoid (Fin r → ℤ) where
  carrier := saturationAddDifferences Q Γ j
  zero_mem' := ⟨1, one_pos, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    exact ⟨n * m, Nat.mul_pos hn hm, mul_nsmul_add_mem_of_nsmul_mem ha hb⟩

theorem coe_saturationAddSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    (saturationAddSubmonoid Q Γ j : Set (Fin r → ℤ)) = saturationAddDifferences Q Γ j := rfl

theorem le_saturationAddSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    Q ≤ saturationAddSubmonoid Q Γ j := fun a ha =>
  ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure (Set.mem_union_left _ ha)⟩

theorem sub_mem_saturationAddSubmonoid (Q : AddSubmonoid (Fin r → ℤ)) {Γ : Set (Fin r → ℤ)} (j : Fin r → ℤ) {g : Fin r → ℤ}
    (hg : g ∈ Γ) : g - j ∈ saturationAddSubmonoid Q Γ j :=
  ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_image_of_mem (fun g => g - j) hg))⟩

theorem mem_saturationAddSubmonoid_of_nsmul_mem (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ saturationAddSubmonoid Q Γ j → a ∈ saturationAddSubmonoid Q Γ j := by
  rintro a n hn ⟨m, hm, h⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_smul]; exact h

theorem saturationAddSubmonoid_fg (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ)
    (hQ : Q.FG) (hΓ : Γ.Finite) : (saturationAddSubmonoid Q Γ j).FG := by
  classical
  obtain ⟨S, hS, -⟩ := hQ.exists_minimal_closure_eq
  have hT : ((S : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ).Finite := S.finite_toSet.union (hΓ.image _)
  set T := hT.toFinset with hTdef
  have hG : AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ) =
      AddSubmonoid.closure (T : Set (Fin r → ℤ)) := by
    rw [hTdef, hT.coe_toFinset, AddSubmonoid.closure_union, AddSubmonoid.closure_union, hS,
      AddSubmonoid.closure_eq]
  let Bd : Fin r → ℤ := fun c => ∑ i : T, |i.1 c|
  let P : Set (Fin r → ℤ) := {y | y ∈ saturationAddDifferences Q Γ j ∧ y ∈ Set.Icc (-Bd) Bd}
  have hP : P.Finite := (Set.finite_Icc (-Bd) Bd).subset fun y hy => hy.2
  have hU : ((T : Set (Fin r → ℤ)) ∪ P).Finite := T.finite_toSet.union hP
  refine (AddSubmonoid.fg_iff _).2 ⟨_, ?_, hU⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    refine Set.union_subset (fun t ht => ⟨1, one_pos, ?_⟩) (fun y hy => hy.1)
    rw [one_smul, hG]; exact AddSubmonoid.subset_closure ht
  · rintro a ⟨n, hn, ha⟩
    rw [hG] at ha
    obtain ⟨κ, hκ⟩ := AddSubmonoid.mem_closure_finset'.mp ha
    set q : T → ℕ := fun i => κ i / n
    set ρ : T → ℕ := fun i => κ i % n
    set y : Fin r → ℤ := a - ∑ i : T, q i • i.1 with hy
    have h1 : ∑ i : T, κ i • i.1 = n • ∑ i : T, q i • i.1 + ∑ i : T, ρ i • i.1 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, ← add_smul, Nat.div_add_mod]
    have hny : n • y = ∑ i : T, ρ i • i.1 := by
      rw [hy, smul_sub, hκ, h1, add_sub_cancel_left]
    have hya : a = ∑ i : T, q i • i.1 + y := by rw [hy, add_sub_cancel]
    rw [hya]
    refine AddSubmonoid.add_mem _ (AddSubmonoid.sum_mem _ fun i _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_union_left _ i.2)) _) ?_
    refine AddSubmonoid.subset_closure (Set.mem_union_right _ ⟨⟨n, hn, ?_⟩, ?_⟩)
    · rw [hG, hny]
      exact AddSubmonoid.sum_mem _ fun i _ =>
        AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.2) _
    · have hb : ∀ c, |y c| ≤ Bd c := by
        intro c
        have hc : (n : ℤ) * y c = ∑ i : T, (ρ i : ℤ) * i.1 c := by
          have := congrFun hny c
          simpa [Finset.sum_apply, nsmul_eq_mul] using this
        have h2 : (n : ℤ) * |y c| ≤ (n : ℤ) * Bd c := by
          calc (n : ℤ) * |y c| = |∑ i : T, (ρ i : ℤ) * i.1 c| := by
                rw [← hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
            _ ≤ ∑ i : T, |(ρ i : ℤ) * i.1 c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : T, (n : ℤ) * |i.1 c| := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (ρ i : ℤ))]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                exact_mod_cast (Nat.mod_lt _ hn).le
            _ = (n : ℤ) * Bd c := by rw [← Finset.mul_sum]
        exact le_of_mul_le_mul_left h2 (by exact_mod_cast hn)
      exact ⟨fun c => by have := abs_le.mp (hb c); simpa using this.1, fun c => (abs_le.mp (hb c)).2⟩

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.SaturationSubmonoid
