import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements
import Foliation.CodimOne.ClosedForms.MaximalIdealPowersAndLimits

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.ClosedForms

variable {K : Type u} [Field K]

section LA

theorem map_aeval_apply_of_intertwines_on {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (T : Module.End K V) (A : Module.End K W) (L : V →ₗ[K] W) (V' : Submodule K V) (hT : ∀ f ∈ V', T f ∈ V')
    (h : ∀ f ∈ V', L (T f) = A (L f)) (p : Polynomial K) :
    ∀ f ∈ V', L (Polynomial.aeval T p f) = Polynomial.aeval A p (L f) := by
  induction p using Polynomial.induction_on with
  | C a => intro f _; rw [Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => intro f hf; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      hp f hf, hq f hf]
  | monomial n a ih =>
    intro f hf
    rw [aeval_C_mul_X_pow_succ, aeval_C_mul_X_pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih _ (hT f hf), h f hf]

theorem span_jointEigenvectors_eq_top [IsAlgClosed K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} (A : ι → Module.End K V) (hss : ∀ j, (A j).IsSemisimple) (hc : ∀ i j, Commute (A i) (A j)) :
    Submodule.span K {v : V | ∃ w : ι → K, ∀ j, A j v = w j • v} = ⊤ := by
  have h := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo A
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) φ)
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top (A i))
  rw [eq_top_iff, ← h]
  refine iSup_le fun χ => ?_
  intro v hv
  refine Submodule.subset_span ⟨χ, fun j => ?_⟩
  have hvj := (Submodule.mem_iInf _).1 hv j
  rw [(hss j).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at hvj
  exact hvj

theorem exists_mem_span_update_eq_top {V : Type*} [AddCommGroup V] [Module K V] (E : Set V) (hE : Submodule.span K E = ⊤)
    (h0 : (0 : V) ∈ E) {σ : Type*} [DecidableEq σ] (v : σ → V) (hv : Submodule.span K (Set.range v) = ⊤) (i : σ) :
    ∃ x ∈ E, Submodule.span K (Set.range (Function.update v i x)) = ⊤ := by
  set W := Submodule.span K (v '' {k | k ≠ i})
  have hWle : ∀ x, W ≤ Submodule.span K (Set.range (Function.update v i x)) := by
    intro x
    apply Submodule.span_mono
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, Function.update_of_ne hk x v⟩
  by_cases hEW : E ⊆ W
  · refine ⟨0, h0, eq_top_iff.2 (le_trans ?_ (hWle 0))⟩
    rw [← hE]; exact Submodule.span_le.2 hEW
  · obtain ⟨x, hxE, hxW⟩ := Set.not_subset.1 hEW
    refine ⟨x, hxE, eq_top_iff.2 ?_⟩
    set U := Submodule.span K (Set.range (Function.update v i x))
    have hxU : x ∈ U := Submodule.subset_span ⟨i, Function.update_self i x v⟩
    have hsup : Submodule.span K (Set.range v) ≤ W ⊔ Submodule.span K {v i} := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hk : k = i
      · subst hk; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hx : x ∈ W ⊔ Submodule.span K {v i} := hsup (hv ▸ Submodule.mem_top)
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hc : c ≠ 0 := by
      rintro rfl; apply hxW; rw [← hyz, zero_smul, add_zero]; exact hy
    have hvi : v i ∈ U := by
      have : v i = c⁻¹ • (x - y) := by
        rw [← hyz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this]
      exact U.smul_mem _ (U.sub_mem hxU (hWle x hy))
    rw [← hv, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk; exact hvi
    · exact hWle x (Submodule.subset_span ⟨k, hk, rfl⟩)

theorem exists_replace_on_finset_span_eq_top {V : Type*} [AddCommGroup V] [Module K V] (E : Set V) (hE : Submodule.span K E = ⊤)
    (h0 : (0 : V) ∈ E) {σ : Type*} [DecidableEq σ] (v : σ → V) (hv : Submodule.span K (Set.range v) = ⊤)
    (F : Finset σ) :
    ∃ v' : σ → V, (∀ i ∈ F, v' i ∈ E) ∧ (∀ i ∉ F, v' i = v i) ∧ Submodule.span K (Set.range v') = ⊤ := by
  induction F using Finset.induction_on with
  | empty => exact ⟨v, by simp, fun _ _ => rfl, hv⟩
  | insert i F hiF ih =>
    obtain ⟨v', h1, h2, h3⟩ := ih
    obtain ⟨x, hxE, hx⟩ := exists_mem_span_update_eq_top E hE h0 v' h3 i
    refine ⟨Function.update v' i x, fun k hk => ?_, fun k hk => ?_, hx⟩
    · rcases Finset.mem_insert.1 hk with rfl | hkF
      · rw [Function.update_self]; exact hxE
      · rw [Function.update_of_ne (by rintro rfl; exact hiF hkF)]; exact h1 k hkF
    · have hki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hki]
      exact h2 k (fun h => hk (Finset.mem_insert_of_mem h))

end LA

section Coord

variable {σ : Type v} [Fintype σ] [DecidableEq σ]

noncomputable def linearCoeffs : MvPowerSeries σ K →ₗ[K] (σ → K) :=
  LinearMap.pi (fun i => coeff (R := K) (Finsupp.single i 1))

noncomputable def linearSeries : (σ → K) →ₗ[K] MvPowerSeries σ K := Fintype.linearCombination K (fun i => (X i : MvPowerSeries σ K))

theorem linearCoeffs_apply (f : MvPowerSeries σ K) (i : σ) : linearCoeffs f i = coeff (Finsupp.single i 1) f := rfl

theorem linearSeries_apply (v : σ → K) : linearSeries v = ∑ i, v i • (X i : MvPowerSeries σ K) := Fintype.linearCombination_apply K _ v

theorem linearCoeffs_linearSeries (v : σ → K) : linearCoeffs (linearSeries v) = v := by
  funext i
  rw [linearCoeffs_apply, linearSeries_apply, map_sum]
  simp_rw [map_smul, coeff_X, smul_eq_mul, mul_ite, _root_.mul_one, MulZeroClass.mul_zero]
  have : ∀ k, (Finsupp.single i 1 = Finsupp.single k (1 : ℕ)) ↔ k = i := fun k => by
    rw [Finsupp.single_left_inj one_ne_zero, eq_comm]
  simp_rw [this]
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

theorem linearSeries_single (b : σ) : linearSeries (Pi.single b 1 : σ → K) = (X b : MvPowerSeries σ K) := by
  rw [linearSeries_apply]
  simp [Pi.single_apply]

theorem linearSeries_mem_maximalIdeal (v : σ → K) : linearSeries v ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  rw [linearSeries_apply]
  refine Ideal.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_maximalIdeal_iff_constantCoeff_eq_zero]; simp

theorem linearCoeffs_eq_zero_of_mem_maximalIdeal_sq (f : MvPowerSeries σ K) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2) :
    linearCoeffs f = 0 := by
  funext i
  rw [linearCoeffs_apply]
  exact coeff_eq_zero_of_mem_maximalIdeal_pow 2 f hf _ (by rw [Finsupp.degree_single]; omega)

theorem exists_eq_single_of_degree_eq_one (e : σ →₀ ℕ) (he : e.degree = 1) : ∃ i, e = Finsupp.single i 1 := by
  have hne : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hne
  have hle : Finsupp.single i 1 ≤ e := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  refine ⟨i, ?_⟩
  have hsplit : e = Finsupp.single i 1 + (e - Finsupp.single i 1) := (add_tsub_cancel_of_le hle).symm
  have hdeg := congrArg Finsupp.degree hsplit
  rw [map_add, Finsupp.degree_single, he] at hdeg
  have h0 : (e - Finsupp.single i 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h0
  rw [hsplit, h0, add_zero]

theorem sub_linearSeries_linearCoeffs_mem_sq (f : MvPowerSeries σ K) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    f - linearSeries (linearCoeffs f) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 := by
  apply mem_maximalIdeal_pow_of_coeff_eq_zero
  intro e he
  by_cases h0 : e.degree = 0
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, (mem_maximalIdeal_iff_constantCoeff_eq_zero f).1 hf,
      (mem_maximalIdeal_iff_constantCoeff_eq_zero _).1 (linearSeries_mem_maximalIdeal _), sub_zero]
  · obtain ⟨i, rfl⟩ := exists_eq_single_of_degree_eq_one e (by omega)
    rw [map_sub, ← linearCoeffs_apply, ← linearCoeffs_apply, linearCoeffs_linearSeries, sub_self]

theorem mem_maximalIdeal_sq_of_linearCoeffs_eq_zero (f : MvPowerSeries σ K) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (hL : linearCoeffs f = 0) : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 := by
  have := sub_linearSeries_linearCoeffs_mem_sq f hf
  rwa [hL, map_zero, sub_zero] at this

end Coord

end Foliation.CodimOne.ClosedForms
