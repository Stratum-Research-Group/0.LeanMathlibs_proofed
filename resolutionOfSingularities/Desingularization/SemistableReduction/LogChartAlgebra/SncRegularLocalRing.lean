import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing MvPolynomial
universe u

section
variable {K : Type u} [Field K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [laurentMonomial_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem piSingle_one_nonneg {r : ℕ} (i : Fin r) : ∀ j, 0 ≤ (Pi.single i (1 : ℤ) : Fin r → ℤ) j := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem piSingle_one_ne_zero {r : ℕ} (i : Fin r) : (Pi.single i (1 : ℤ) : Fin r → ℤ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

theorem isRegularLocalRing_and_exists_params_of_snc (hB : SubalgebraSpectrumProperties k) (hP : DimensionFormulaAtPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R]
    (hR : IsPoint R) (hS : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) :
    IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
      Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)} := by
  obtain ⟨C, hQ⟩ := hS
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
          have hM : ((∏ l, C.e l ^ a l : Kˣ) : K) = (⟨laurentMonomial C.e b, laurentMonomial_mem_of_nonneg R C.e (fun l => (he l).1) b hb⟩ : R) •
              ((z (Fin.castAdd C.c i) : R) : K) := by
            show laurentMonomial C.e a = laurentMonomial C.e b * _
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
  refine ⟨?_, C.r + C.c, z, Finset.univ.map (Fin.castAddEmb C.c), hspan, hdim, ?_⟩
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
  · obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
    rw [hrad]
    have hprod : ((∏ i ∈ Finset.univ.map (Fin.castAddEmb C.c), z i : R) : K) = laurentMonomial C.e (fun _ => 1) := by
      rw [Finset.prod_map, laurentMonomial_const_one_eq_prod]
      simp only [Fin.castAddEmb_apply, hzl]
      push_cast
      rfl
    rw [hprod]
    have hpos : ∀ i, 1 ≤ a₀ i := by
      intro i
      obtain ⟨n, hn⟩ := hord _ (hsi i)
      have h1 := (hQ _).1 hn i
      have h0 := (hQ _).1 ha₀ i
      by_contra hc
      have : a₀ i = 0 := by omega
      simp [this] at h1
    have hemR : ∀ l, (C.e l : K) ∈ R := fun l => (he l).1
    apply Set.Subset.antisymm
    · apply radical_subset_of_pow_mem_spanIn R 1
      rw [pow_one, mem_spanIn_singleton]
      refine ⟨laurentMonomial C.e (a₀ - fun _ => 1), laurentMonomial_mem_of_nonneg R C.e hemR _ (fun i => by simp; linarith [hpos i]), ?_⟩
      show laurentMonomial C.e a₀ = _
      rw [← laurentMonomial_add]; congr 1; abel
    · set N := ∑ i, (a₀ i).toNat
      apply radical_subset_of_pow_mem_spanIn R N
      rw [mem_spanIn_singleton]
      have hle : ∀ i, a₀ i ≤ N := by
        intro i
        have h1 : (a₀ i).toNat ≤ N :=
          Finset.single_le_sum (f := fun j => (a₀ j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 := Int.toNat_of_nonneg ((hQ _).1 ha₀ i)
        omega
      refine ⟨laurentMonomial C.e ((N • fun _ => (1 : ℤ)) - a₀), laurentMonomial_mem_of_nonneg R C.e hemR _ (fun i => by simp; linarith [hle i]), ?_⟩
      show laurentMonomial C.e (fun _ => 1) ^ N = _ * laurentMonomial C.e a₀
      rw [← laurentMonomial_nsmul, ← laurentMonomial_add]; congr 1; abel

end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity
