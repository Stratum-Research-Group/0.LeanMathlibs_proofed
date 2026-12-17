import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularLocalRing
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
open scoped BigOperators
namespace Desingularization.SemistableReduction.SemistableCharts.StalkSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing MvPolynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isRegularLocalRing_and_exists_parameters_of_logCoordinates (hB : SubalgebraSpectrumProperties k) (hP : DimensionFormulaAtPoint k) (πR : Set K) (R : Subalgebra k K) [IsLocalRing R]
    (hR : IsPoint R) (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    IsRegularLocalRing R ∧ ∃ z : Fin (C.r + C.c) → R,
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = (C.r + C.c : ℕ) ∧
      ((∏ i ∈ Finset.univ.map (Fin.castAddEmb C.c), z i : R) : K) = ∏ i, (C.e i : K) := by
  obtain ⟨-, -, -, hNoeth, -, -, -⟩ := hB.pt hR
  have hsi : ∀ i, Pi.single i (1 : ℤ) ∈ C.Q := fun i => (hQ _).2 (piSingle_one_nonneg i)
  have he : ∀ i, (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro i; rw [C.maxl]
    exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, hsi i, piSingle_one_ne_zero i, (laurentMonomial_single C.e i).symm⟩)
  have hy : ∀ j, C.y j ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro j; rw [C.maxl]
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  set eR : Fin C.r → R := fun i => ⟨C.e i, (he i).1⟩
  set yR : Fin C.c → R := fun j => ⟨C.y j, (hy j).1⟩
  set z : Fin (C.r + C.c) → R := Fin.append eR yR
  have hzl : ∀ i, z (Fin.castAdd C.c i) = eR i := fun i => Fin.append_left _ _ i
  have hzr : ∀ j, z (Fin.natAdd C.r j) = yR j := fun j => Fin.append_right _ _ j
  have hspan : Ideal.span (Set.range z) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hzl]; exact (coe_mem_nonUnits_iff_mem_maximalIdeal R _).1 (he i)
      · rw [hzr]; exact (coe_mem_nonUnits_iff_mem_maximalIdeal R _).1 (hy j)
    · intro x hx
      have h1 : (x : K) ∈ Desingularization.LogRegularModels.nonUnits R := (coe_mem_nonUnits_iff_mem_maximalIdeal R x).2 hx
      rw [C.maxl] at h1
      have h2 : Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ⊆
          Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' Set.range z) := by
        unfold Desingularization.LogRegularModels.spanIn
        rw [SetLike.coe_subset_coe, Submodule.span_le]
        rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
        · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
          have hai : 0 ≤ a i := (hQ a).1 ha i
          have hai1 : 1 ≤ a i := by
            have : a i ≠ 0 := by simpa using hi
            omega
          set b := a - Pi.single i 1
          have hb : ∀ l, 0 ≤ b l := by
            intro l; by_cases hl : l = i
            · subst hl; simp [b]; exact hai1
            · simp [b, hl]; exact (hQ a).1 ha l
          have hab : a = Pi.single i 1 + b := by simp [b]
          have hM : ((∏ l, C.e l ^ a l : Kˣ) : K) = (⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.laurentMonomial C.e b, laurentMonomial_mem_of_nonneg R C.e (fun l => (he l).1) b hb⟩ : R) •
              ((z (Fin.castAdd C.c i) : R) : K) := by
            show Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.laurentMonomial C.e a = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.laurentMonomial C.e b * _
            rw [hzl, hab, laurentMonomial_add, laurentMonomial_single, mul_comm]
          rw [hM]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
        · exact Submodule.subset_span ⟨z (Fin.natAdd C.r j), ⟨_, rfl⟩, by rw [hzr]⟩
      have h3 := h2 h1
      rw [spanIn_image_eq_image_span] at h3
      obtain ⟨x', hx', hxx⟩ := h3
      rwa [← Subtype.coe_injective hxx]
  have hres := trdeg_residueField_eq R C.W C.res
  obtain ⟨h, d', hdim, hd', hsum⟩ := hP K R (C.r + C.c + C.d) hR C.dim
  have hdd : d' = C.d := by
    rw [hres] at hd'; exact_mod_cast hd'.symm
  have hh : h = C.r + C.c := by omega
  subst hh
  refine ⟨?_, z, hspan, hdim, ?_⟩
  · apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hspan, hdim]
    have h1 : (Ideal.span (Set.range z)).spanFinrank ≤ (Set.range z).ncard :=
      Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ C.r + C.c := by
      rw [← Set.image_univ]
      calc (z '' Set.univ).ncard ≤ (Set.univ : Set (Fin (C.r + C.c))).ncard :=
            Set.ncard_image_le Set.finite_univ
        _ = C.r + C.c := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast h1.trans h2
  · rw [Finset.prod_map]
    simp only [Fin.castAddEmb_apply, hzl]
    push_cast
    rfl

theorem isRegularLocalRing_and_exists_monomial_of_isSemistableAt [Desingularization.PerfectBaseField k] (ϖ : K) (R : Subalgebra k K) [IsLocalRing R] (hR : IsPoint R) (h : Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ R) :
    IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (I : Finset (Fin m)) (e : Rˣ),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
      ϖ = ((e : R) : K) * ((∏ i ∈ I, z i : R) : K) ∧ (I.Nonempty ∨ Desingularization.LogRegularModels.IsUnitIn R ϖ) := by
  obtain ⟨C, hQ, hU⟩ := h
  obtain ⟨hreg, z, hspan, hdim, hprod⟩ := isRegularLocalRing_and_exists_parameters_of_logCoordinates (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k) _ R hR C hQ
  have hne : (∏ i, (C.e i : K)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (C.e i).ne_zero
  let u : Rˣ :=
    { val := ⟨_, hU.1⟩, inv := ⟨_, hU.2.2⟩,
      val_inv := Subtype.ext (mul_inv_cancel₀ hU.2.1), inv_val := Subtype.ext (inv_mul_cancel₀ hU.2.1) }
  refine ⟨hreg, _, z, Finset.univ.map (Fin.castAddEmb C.c), u, hspan, hdim, ?_, ?_⟩
  · rw [hprod]
    show ϖ = ϖ * (∏ i, (C.e i : K))⁻¹ * _
    rw [inv_mul_cancel_right₀ hne]
  · by_cases hr : C.r = 0
    · right
      have hemp : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
      have : (∏ i, (C.e i : K)) = 1 := Finset.prod_of_isEmpty _
      rw [this, inv_one, mul_one] at hU
      exact hU
    · left
      exact ⟨Fin.castAddEmb C.c ⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩

end Desingularization.SemistableReduction.SemistableCharts.StalkSubalgebra
