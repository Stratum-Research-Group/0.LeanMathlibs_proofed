import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularLocalRing
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing MvPolynomial
universe u

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  zero_mem' _ := le_rfl

theorem eq_sum_toNat_smul_single {r : ℕ} (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    a = ∑ i, (a i).toNat • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
    (by simp)]
  simp [Int.toNat_of_nonneg (ha j)]

theorem nonnegOrthant_fg (r : ℕ) : (nonnegOrthant r).FG := by
  classical
  let s := Finset.univ.image fun i => (Pi.single i (1 : ℤ) : Fin r → ℤ)
  refine (AddSubmonoid.fg_iff _).2 ⟨↑s, le_antisymm ?_ ?_, s.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact piSingle_one_nonneg i
  · intro a ha
    rw [eq_sum_toNat_smul_single a ha]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (by simp [s])) _

theorem mem_nonnegOrthant_of_nsmul_mem {r : ℕ} (a : Fin r → ℤ) (n : ℕ) (hn : 0 < n) (h : n • a ∈ nonnegOrthant r) : a ∈ nonnegOrthant r := by
  intro i
  have := h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  by_contra hc
  have : (n : ℤ) * a i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) (by omega)
  omega

theorem closure_nonnegOrthant_eq_top (r : ℕ) : AddSubgroup.closure (nonnegOrthant r : Set (Fin r → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have h : a = (fun i => ((a i).toNat : ℤ)) - (fun i => ((-a i).toNat : ℤ)) := by
    funext i; simp
  rw [h]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure fun i => by simp)
    (AddSubgroup.subset_closure fun i => by simp)

theorem exists_nsmul_one_sub_mem_nonnegOrthant {r : ℕ} (a : Fin r → ℤ) (ha : a ∈ nonnegOrthant r) :
    ∃ n : ℕ, n • (fun _ => (1 : ℤ)) - a ∈ nonnegOrthant r := by
  refine ⟨∑ i, (a i).toNat, fun i => ?_⟩
  have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
    Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 := Int.toNat_of_nonneg (ha i)
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
  omega

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset_spanIn (R : Subalgebra k K) {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  unfold Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.coe_subset_coe, Submodule.span_le]; exact h

theorem ne_zero_of_span_eq_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R] {m : ℕ} (z : Fin m → R)
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) (j : Fin m) :
    z j ≠ 0 := by
  intro hj
  have h1 : maximalIdeal R ≤ Ideal.span (z '' {j}ᶜ) := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi; rw [hj]; exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨i, hi, rfl⟩
  have h2 : (maximalIdeal R).spanFinrank ≤ (z '' {j}ᶜ).ncard := by
    rw [le_antisymm h1 (by rw [← hspan]; exact Ideal.span_mono (Set.image_subset_range _ _))]
    exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
  have h3 : (z '' {j}ᶜ).ncard ≤ m - 1 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.compl_eq_univ_sdiff, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ j), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [hdim] at h4
  have h6 : (((maximalIdeal R).spanFinrank : ℕ) : WithBot ℕ∞) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast h2.trans h3
  have h7 : ((m : ℕ) : WithBot ℕ∞) ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := h4.trans h6
  have h5 : m ≤ m - 1 := by exact_mod_cast h7
  have := j.2
  omega

end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity
