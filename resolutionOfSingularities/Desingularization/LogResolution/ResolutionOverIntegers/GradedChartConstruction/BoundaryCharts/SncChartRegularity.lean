import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityOfSncCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}

theorem isUnitIn_iff_isUnit (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one e, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem prod_chartUnits_zpow_single (C : LogCoordinates (k := k) (K := K) R πR) (i : Fin C.r) :
    ((∏ j, C.e j ^ (Pi.single i 1 : Fin C.r → ℤ) j : Kˣ) : K) = (C.e i : K) := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem prod_chartUnits_zpow_eq_mul (C : LogCoordinates (k := k) (K := K) R πR) (a : Fin C.r → ℤ) (i : Fin C.r) :
    ((∏ j, C.e j ^ a j : Kˣ) : K) =
      (C.e i : K) * ((∏ j, C.e j ^ ((a - Pi.single i 1 : Fin C.r → ℤ) j) : Kˣ) : K) := by
  rw [← prod_chartUnits_zpow_single C i, ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext j
  rw [← zpow_add]
  congr 1
  simp

theorem isRegularLocalRing_of_isSncAt {π : IdealSheaf k K} [IsLocalRing R] [IsNoetherianRing R] (h : IsSncAt π R) :
    IsRegularLocalRing R := by
  classical
  obtain ⟨C, hQ⟩ := h
  have hsing : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := fun i => (hQ _).2 (fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h])
  have hsing0 : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ≠ 0 := fun i h => by
    simpa using congrFun h i
  let f : Fin C.r ⊕ Fin C.c → R :=
    Sum.elim (fun i => ⟨C.e i, prod_chartUnits_zpow_single C i ▸ C.mem _ (hsing i)⟩) (fun j => ⟨C.y j, C.yR j⟩)
  have hmax : maximalIdeal R = Ideal.span (Set.range f) := by
    apply le_antisymm
    · intro x hx
      have hxN : (x : K) ∈ nonUnitsIn R := ⟨x.2, fun hu => ((mem_maximalIdeal x).1 hx) ((isUnitIn_iff_isUnit x).1 hu)⟩
      rw [C.maxl] at hxN
      let N : Submodule R K := Submodule.map (Algebra.linearMap R K) (Ideal.span (Set.range f))
      have hle : Submodule.span R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ≤ N := by
        rw [Submodule.span_le]
        rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
        · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
            by_contra hc
            push Not at hc
            exact ha0 (funext hc)
          have hai : 1 ≤ a i := by have := (hQ a).1 ha i; omega
          have hb : a - Pi.single i 1 ∈ C.Q := (hQ _).2 (fun j => by
            by_cases h : j = i
            · subst h; simp; omega
            · simp [h]; exact (hQ a).1 ha j)
          refine Submodule.mem_map.2 ⟨f (Sum.inl i) * ⟨_, C.mem _ hb⟩, Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩), ?_⟩
          simp [f, prod_chartUnits_zpow_eq_mul C a i]
        · exact Submodule.mem_map.2 ⟨f (Sum.inr j), Ideal.subset_span ⟨_, rfl⟩, rfl⟩
      obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.1 (hle hxN)
      have : x' = x := Subtype.ext hxx'
      exact this ▸ hx'
    · rw [Ideal.span_le]
      rintro _ ⟨i | j, rfl⟩
      · have hN : ((f (Sum.inl i) : R) : K) ∈ nonUnitsIn R := by
          rw [C.maxl]
          exact Submodule.subset_span (Or.inl ⟨_, hsing i, hsing0 i, (prod_chartUnits_zpow_single C i).symm⟩)
        exact (mem_maximalIdeal _).2 fun hu => hN.2 ((isUnitIn_iff_isUnit _).2 hu)
      · have hN : ((f (Sum.inr j) : R) : K) ∈ nonUnitsIn R := by
          rw [C.maxl]
          exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
        exact (mem_maximalIdeal _).2 fun hu => hN.2 ((isUnitIn_iff_isUnit _).2 hu)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [C.dim, hmax]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range f)
  have h2 : (Set.range f).ncard ≤ C.r + C.c := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ]; simp)
  exact_mod_cast h1.trans h2

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityOfSncCharts
