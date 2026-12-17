import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

universe u

section

variable {Λ : Type u} [CommRing Λ]

theorem exists_isUnit_of_isUnit_sum [IsLocalRing Λ] {ι : Type*} (s : Finset ι) (f : ι → Λ)
    (h : IsUnit (∑ i ∈ s, f i)) : ∃ i ∈ s, IsUnit (f i) := by
  by_contra hne0
  have hne : ∀ i ∈ s, ¬ IsUnit (f i) := fun i hi hu => hne0 ⟨i, hi, hu⟩
  exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
    (Ideal.sum_mem _ fun i hi => (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hne i hi)))) h

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_transpose_mul_eq_of_isUnit (G : Matrix n n Λ) (hG : IsUnit G) (v : n → Λ) :
    ∃ w : n → Λ, ∀ l, v l = ∑ s, G s l * w s := by
  have hd : IsUnit G.transpose.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det G).mp hG
  refine ⟨Matrix.mulVec G.transpose⁻¹ v, fun l => ?_⟩
  have h1 : Matrix.mulVec G.transpose (Matrix.mulVec G.transpose⁻¹ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have h2 := congrFun h1 l
  simpa [Matrix.mulVec, dotProduct] using h2.symm

theorem eq_of_transpose_mul_eq_of_isUnit (G : Matrix n n Λ) (hG : IsUnit G) (w w' : n → Λ)
    (h : ∀ l, ∑ s, G s l * w s = ∑ s, G s l * w' s) : w = w' := by
  have hd : IsUnit G.transpose.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hv : Matrix.mulVec G.transpose w = Matrix.mulVec G.transpose w' := by
    funext l; simpa [Matrix.mulVec, dotProduct] using h l
  calc w = Matrix.mulVec (G.transpose⁻¹ * G.transpose) w := by
        rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
    _ = Matrix.mulVec G.transpose⁻¹ (Matrix.mulVec G.transpose w) := by rw [Matrix.mulVec_mulVec]
    _ = Matrix.mulVec G.transpose⁻¹ (Matrix.mulVec G.transpose w') := by rw [hv]
    _ = w' := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]

open Matrix in
theorem matrix_eq_zero_of_congr_eq_zero (G D : Matrix n n Λ) (hG : IsUnit G)
    (h : ∀ i j, ∑ a, ∑ b, G a i * G b j * D a b = 0) : D = 0 := by
  have hd : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hdt : IsUnit Gᵀ.det := by rw [Matrix.det_transpose]; exact hd
  have h0 : Gᵀ * D * G = 0 := by
    ext i j
    rw [Matrix.zero_apply, ← h i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  calc D = (Gᵀ⁻¹ * Gᵀ) * D * (G * G⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hdt, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul, Matrix.mul_one]
    _ = Gᵀ⁻¹ * (Gᵀ * D * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

end

theorem existsUnique_transport_of_jetBasisChange : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetFrameTransitionUnique := by
  classical
  unfold JetFrameTransitionUnique
  intro R _ J Λ _ _ ε lam
  obtain ⟨w, hw⟩ := exists_transpose_mul_eq_of_isUnit ε.matrix ε.matrix_unitCoeff lam.coords
  have hunit : ∑ l, ε.target (J.unitCoeff l) * w l = 1 := by
    refine Eq.trans ?_ lam.unit_relation
    simp_rw [hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ε.matrix_one s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hmul : ∀ i j, J.DegreesInRange i j → w i * w j = ∑ l, ε.target (J.mulCoeff i j l) * w l := by
    let D : Matrix (Fin J.rank) (Fin J.rank) Λ := fun a b =>
      if J.DegreesInRange a b then w a * w b - ∑ s, ε.target (J.mulCoeff a b s) * w s else 0
    have hD : D = 0 := by
      refine matrix_eq_zero_of_congr_eq_zero ε.matrix D ε.matrix_unitCoeff fun i j => ?_
      by_cases hij : J.DegreesInRange i j
      · have key : ∀ a b, ε.matrix a i * ε.matrix b j * D a b =
            ε.matrix a i * ε.matrix b j * (w a * w b - ∑ s, ε.target (J.mulCoeff a b s) * w s) := by
          intro a b
          by_cases ha : ε.matrix a i = 0
          · simp [ha]
          by_cases hb : ε.matrix b j = 0
          · simp [hb]
          have hab : J.DegreesInRange a b := by
            unfold JetPresentation.DegreesInRange
            rw [ε.matrix_degree a i ha, ε.matrix_degree b j hb]; exact hij
          simp [D, hab]
        simp_rw [key]
        have e1 : lam.coords i * lam.coords j = ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * (w a * w b) := by
          rw [hw i, hw j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        have e2 : ∑ l, ε.source (J.mulCoeff i j l) * lam.coords l =
            ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ∑ s, ε.target (J.mulCoeff a b s) * w s := by
          calc ∑ l, ε.source (J.mulCoeff i j l) * lam.coords l
              = ∑ s, (∑ l, ε.matrix s l * ε.source (J.mulCoeff i j l)) * w s := by
                simp_rw [hw, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ s, (∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ε.target (J.mulCoeff a b s)) * w s := by
                simp_rw [ε.matrix_mul i j hij]
            _ = ∑ a, ∑ b, ε.matrix a i * ε.matrix b j * ∑ s, ε.target (J.mulCoeff a b s) * w s := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← e1, ← e2, lam.mul_relation i j hij, sub_self]
      · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases ha : ε.matrix a i = 0
        · simp [ha]
        by_cases hb : ε.matrix b j = 0
        · simp [hb]
        have hab : ¬ J.DegreesInRange a b := by
          unfold JetPresentation.DegreesInRange
          rw [ε.matrix_degree a i ha, ε.matrix_degree b j hb]; exact hij
        simp [D, hab]
    intro i j hij
    have h := congrFun (congrFun hD i) j
    simp only [D, hij, if_true, Matrix.zero_apply] at h
    exact sub_eq_zero.mp h
  have hspec : ∃ i j, (∃ n, J.degree i = (n + 1, 0)) ∧ (∃ n', J.degree j = (0, n' + 1)) ∧
      IsUnit (w i * w j) := by
    obtain ⟨i, j, hi, hj, hu⟩ := lam.coords_spec
    obtain ⟨hui, huj⟩ := IsUnit.mul_iff.mp hu
    rw [hw i] at hui
    rw [hw j] at huj
    obtain ⟨s, -, hs⟩ := exists_isUnit_of_isUnit_sum Finset.univ (fun s => ε.matrix s i * w s) hui
    obtain ⟨t, -, ht⟩ := exists_isUnit_of_isUnit_sum Finset.univ (fun s => ε.matrix s j * w s) huj
    obtain ⟨hs1, hs2⟩ := IsUnit.mul_iff.mp hs
    obtain ⟨ht1, ht2⟩ := IsUnit.mul_iff.mp ht
    refine ⟨s, t, ?_, ?_, hs2.mul ht2⟩
    · rw [ε.matrix_degree s i hs1.ne_zero]; exact hi
    · rw [ε.matrix_degree t j ht1.ne_zero]; exact hj
  refine ⟨⟨w, hunit, hmul, hspec⟩, hw, ?_⟩
  intro lam' hlam'
  have hc : lam'.coords = w := eq_of_transpose_mul_eq_of_isUnit ε.matrix ε.matrix_unitCoeff _ _
    (fun l => (hlam' l).symm.trans (hw l))
  cases lam'
  simp only at hc
  subst hc
  rfl

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
