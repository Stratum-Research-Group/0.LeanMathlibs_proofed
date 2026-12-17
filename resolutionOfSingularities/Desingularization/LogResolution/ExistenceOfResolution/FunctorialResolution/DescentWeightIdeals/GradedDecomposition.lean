import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
section

open DirectSum

@[instance_reducible]
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) (h1 : DirectSum.IsInternal 𝒜)
    (h2 : SetLike.GradedMonoid 𝒜) : GradedRing 𝒜 :=
  { h1.chooseDecomposition, h2 with }

section
variable {A B : Type*} [CommRing A] [CommRing B] (𝒜 : ℤ → AddSubgroup A) (ℬ : ℤ → AddSubgroup B)
  [GradedRing 𝒜] [GradedRing ℬ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_of_decompose_eq_zero {x : A} {i : ℤ} (h : ∀ j, j ≠ i → (decompose 𝒜 x j : A) = 0) : x ∈ 𝒜 i := by
  classical
  rw [← sum_support_decompose 𝒜 x]
  refine AddSubgroup.sum_mem _ fun j hj => ?_
  by_cases hji : j = i
  · subst hji; exact (decompose 𝒜 x j).2
  · rw [h j hji]; exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_inv_mem_neg (u : Aˣ) {d : ℤ} (hu : (u : A) ∈ 𝒜 d) : ((u⁻¹ : Aˣ) : A) ∈ 𝒜 (-d) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.mem_of_decompose_eq_zero 𝒜 fun j hj => ?_
  have h1 : (decompose 𝒜 ((u : A) * ((u⁻¹ : Aˣ) : A)) (d + j) : A) = (u : A) * decompose 𝒜 ((u⁻¹ : Aˣ) : A) j :=
    coe_decompose_mul_add_of_left_mem 𝒜 hu
  have h0 : d + j ≠ 0 := fun e => hj (by omega)
  rw [Units.mul_inv, decompose_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜) (Ne.symm h0)] at h1
  have := congrArg (fun t => ((u⁻¹ : Aˣ) : A) * t) h1
  simp only [mul_zero] at this
  rw [this, ← mul_assoc, Units.inv_mul, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_zpow_mem (u : Aˣ) {d : ℤ} (hu : (u : A) ∈ 𝒜 d) (n : ℤ) : ((u ^ n : Aˣ) : A) ∈ 𝒜 (d * n) := by
  rcases n with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    have := SetLike.pow_mem_graded k hu
    rwa [nsmul_eq_mul, mul_comm] at this
  · rw [zpow_negSucc]
    have h1 : ((u ^ (k + 1) : Aˣ) : A) ∈ 𝒜 ((k + 1 : ℕ) • d) := by
      rw [Units.val_pow_eq_pow_val]; exact SetLike.pow_mem_graded (k + 1) hu
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_inv_mem_neg 𝒜 _ h1
    have e : -((k + 1 : ℕ) • d) = d * Int.negSucc k := by rw [Int.negSucc_eq, nsmul_eq_mul]; push_cast; ring
    rwa [e] at this

variable {𝒜 ℬ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded (φ : A →+* B) (hφ : ∀ m a, a ∈ 𝒜 m → φ a ∈ ℬ m) (a : A) (m : ℤ) :
    (decompose ℬ (φ a) m : B) = φ (decompose 𝒜 a m) := by
  classical
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    by_cases h : (‹ℤ›) = m
    · subst h
      rw [decompose_of_mem_same ℬ (hφ _ _ x.2), decompose_coe, of_eq_same]
    · rw [decompose_of_mem_ne ℬ (hφ _ _ x.2) h, decompose_of_mem_ne 𝒜 x.2 h, map_zero]
  | add x y hx hy => simp [decompose_add, hx, hy]

end

section
variable {A B : Type*} [CommRing A] [CommRing B] {𝒜 : ℤ → AddSubgroup A} {ℬ : ℤ → AddSubgroup B}
  [GradedRing 𝒜] [GradedRing ℬ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_decompose_not_mem (P : Ideal A) {f : A} (hf : f ∉ P) : ∃ m, (decompose 𝒜 f m : A) ∉ P := by
  classical
  by_contra h
  push Not at h
  exact hf (sum_support_decompose 𝒜 f ▸ Ideal.sum_mem _ fun j _ => h j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_homogeneous_fraction (φ : A →+* B) (hφ : ∀ m a, a ∈ 𝒜 m → φ a ∈ ℬ m) (P : Ideal A) [P.IsPrime] (r : ℕ) (hr : 1 ≤ r)
    (u : Aˣ) (hu : (u : A) ∈ 𝒜 (-(r : ℤ))) (l : ℤ) (b : B) (hb : b ∈ ℬ l) (f a : A) (hf : f ∉ P)
    (hba : b * φ f = φ a) : ∃ a' ∈ 𝒜 l, ∃ d, d ∉ P ∧ b * φ d = φ a' := by
  obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_decompose_not_mem (𝒜 := 𝒜) P hf
  set fm : A := (decompose 𝒜 f m : A) with hfm_def
  have hfm : fm ∈ 𝒜 m := (decompose 𝒜 f m).2
  have h1 : b * φ fm = φ (decompose 𝒜 a (l + m)) := by
    have e1 := congrArg (fun t => (decompose ℬ t (l + m) : B)) hba
    simp only at e1
    rw [coe_decompose_mul_add_of_left_mem ℬ hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded φ hφ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.decompose_map_of_graded φ hφ] at e1
    exact e1
  have hum := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_zpow_mem 𝒜 u hu m
  refine ⟨(decompose 𝒜 a (l + m) : A) * fm ^ (r - 1) * ((u ^ m : Aˣ) : A), ?_, fm ^ r * ((u ^ m : Aˣ) : A), ?_, ?_⟩
  · have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (decompose 𝒜 a (l + m)).2 (SetLike.pow_mem_graded (r - 1) hfm)) hum
    have e : l + m + (r - 1) • m + -(r : ℤ) * m = l := by
      rw [nsmul_eq_mul, Nat.cast_sub hr]; push_cast; ring
    rwa [e] at this
  · rw [Ideal.mul_unit_mem_iff_mem P (Units.isUnit _)]
    exact fun h => hm (Ideal.IsPrime.mem_of_pow_mem ‹_› r h)
  · have er : fm ^ r = fm * fm ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [er, map_mul, map_mul, map_mul, map_mul, ← mul_assoc, ← mul_assoc, h1]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
