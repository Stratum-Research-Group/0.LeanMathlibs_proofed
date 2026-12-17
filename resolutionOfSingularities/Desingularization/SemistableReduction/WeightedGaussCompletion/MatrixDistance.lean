import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisProperties
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius

section
variable {p : ℕ}

theorem sum_prod_pow_mul_pow_comp_equiv {E : Type u} [CommRing E] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (e : σ ≃ τ) (u : τ → E) (a : (σ → Fin p) → E) :
    ∑ I : σ → Fin p, (∏ m, (u ∘ e) m ^ (I m : ℕ)) * a I ^ p =
      ∑ J : τ → Fin p, (∏ t, u t ^ (J t : ℕ)) * a (J ∘ e) ^ p := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun I => ?_
  have h1 : ((Equiv.arrowCongr e (Equiv.refl (Fin p))) I) ∘ e = I := by
    funext m; simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 1
  refine Fintype.prod_equiv e _ _ fun m => ?_
  simp [Equiv.arrowCongr_apply]

theorem orthoPBasis_comp_equiv {E : Type u} [NormedField E] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (e : σ ≃ τ) (u : τ → E) (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (u ∘ e) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := h.1 x
    refine ⟨fun I => a (I ∘ e.symm), ?_⟩
    rw [sum_prod_pow_mul_pow_comp_equiv]
    convert ha using 3 with J
    congr 2; funext t; simp
  · have := (h.2 (fun K => a (K ∘ e)) (J ∘ e.symm))
    rw [sum_prod_pow_mul_pow_comp_equiv]
    refine ⟨?_, fun m => this.2 (e m)⟩
    have h2 : J ∘ e.symm ∘ e = J := by funext m; simp
    simpa [Function.comp_assoc, h2] using this.1

theorem isOrthonormalPBasis_map_of_surjective_isometry {A B : Type u} [NormedField A] [NormedField B] {σ : Type} [Fintype σ] [DecidableEq σ]
    (φ : A →+* B) (hs : Function.Surjective φ) (hn : ∀ x, ‖φ x‖ = ‖x‖) (u : σ → A)
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => φ (u s)) := by
  refine ⟨fun y => ?_, fun b J => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨a, ha⟩ := h.1 x
    exact ⟨fun I => φ (a I), by rw [ha]; simp [map_sum, map_prod, map_pow, map_mul]⟩
  · choose a ha using fun I => hs (b I)
    have e1 : b = fun I => φ (a I) := funext fun I => (ha I).symm
    subst e1
    have := h.2 a J
    refine ⟨?_, fun m => by rw [hn]; exact this.2 m⟩
    have e2 : ∑ I, (∏ m, φ (u m) ^ (I m : ℕ)) * φ (a I) ^ p =
        φ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) := by
      simp [map_sum, map_prod, map_pow, map_mul]
    rw [e2, hn, hn]; exact this.1

end

section
variable {m : ℕ}

theorem inv_map_eq_map_inv {K L : Type u} [Field K] [Field L] (f : K →+* L)
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) : (M.map f)⁻¹ = M⁻¹.map f := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hM, Matrix.map_one f (map_zero f) (map_one f)]

theorem isUnit_det_of_lowerTriangular {K : Type u} [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M (fun i j h => ht i j h)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)

theorem matrixDistLe_map_iff {K L : Type u} [NormedField K] [NormedField L] (f : K →+* L)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (A B : Matrix (Fin m) (Fin m) K) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (ρ : ℝ) : MatrixDistLe (A.map f) (B.map f) ρ ↔ MatrixDistLe A B ρ := by
  have e1 : A.map f * (B.map f)⁻¹ = (A * B⁻¹).map f := by
    rw [inv_map_eq_map_inv f B hB, Matrix.map_mul]
  have e2 : B.map f * (A.map f)⁻¹ = (B * A⁻¹).map f := by
    rw [inv_map_eq_map_inv f A hA, Matrix.map_mul]
  simp only [MatrixDistLe, e1, e2, Matrix.map_apply, hf]

theorem matrixDistLe_symm {K : Type u} [NormedField K] {A B : Matrix (Fin m) (Fin m) K} {ρ : ℝ}
    (h : MatrixDistLe A B ρ) : MatrixDistLe B A ρ := fun a l => ⟨(h a l).2, (h a l).1⟩

theorem matrixDistLe_mono {K : Type u} [NormedField K] {A B : Matrix (Fin m) (Fin m) K} {ρ ρ' : ℝ}
    (h : MatrixDistLe A B ρ) (hρ : ρ ≤ ρ') : MatrixDistLe A B ρ' :=
  fun a l => ⟨(h a l).1.trans hρ, (h a l).2.trans hρ⟩

theorem norm_mul_apply_le_mul {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X Y : Matrix (Fin m) (Fin m) K} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hX : ∀ a l, ‖X a l‖ ≤ r)
    (hY : ∀ a l, ‖Y a l‖ ≤ s) (a l : Fin m) : ‖(X * Y) a l‖ ≤ r * s := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hX a k) (hY k l) (norm_nonneg _) hr

theorem matrixDistLe_trans {K : Type u} [NormedField K] [IsUltrametricDist K]
    {A B C : Matrix (Fin m) (Fin m) K} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hB : IsUnit B.det)
    (h1 : MatrixDistLe A B r) (h2 : MatrixDistLe B C s) : MatrixDistLe A C (r * s) := by
  intro a l
  have e1 : A * C⁻¹ = (A * B⁻¹) * (B * C⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
  have e2 : C * A⁻¹ = (C * B⁻¹) * (B * A⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [e1]; exact norm_mul_apply_le_mul hr hs (fun a l => (h1 a l).1) (fun a l => (h2 a l).1) a l
  · rw [e2, mul_comm r s]; exact norm_mul_apply_le_mul hs hr (fun a l => (h2 a l).2) (fun a l => (h1 a l).2) a l

theorem matrixDistLe_one_of_forall_one_lt {K : Type u} [NormedField K] {A B : Matrix (Fin m) (Fin m) K}
    (h : ∀ r : ℝ, 1 < r → MatrixDistLe A B r) : MatrixDistLe A B 1 := by
  intro a l
  refine ⟨le_of_forall_gt fun r hr => ?_, le_of_forall_gt fun r hr => ?_⟩
  · exact lt_of_le_of_lt (h ((1 + r) / 2) (by linarith) a l).1 (by linarith)
  · exact lt_of_le_of_lt (h ((1 + r) / 2) (by linarith) a l).2 (by linarith)

end

section

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

theorem sphericallyComplete_of_surjective_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A → B)
    (hs : Function.Surjective e) (hd : ∀ x y, dist (e x) (e y) = dist x y)
    (h : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete B := by
  intro S hS hpair
  let S' : Set (A × ℝ) := {q | (e q.1, q.2) ∈ S}
  obtain ⟨⟨b0, r0⟩, h0⟩ := hS
  obtain ⟨a0, rfl⟩ := hs b0
  obtain ⟨c, hc⟩ := h S' ⟨(a0, r0), h0⟩ (by
    rintro ⟨a, r⟩ ha ⟨a', r'⟩ ha'
    obtain ⟨y, hy1, hy2⟩ := hpair _ ha _ ha'
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨x, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, hd] using hy1
    · simpa [Metric.mem_closedBall, hd] using hy2)
  refine ⟨e c, Set.mem_iInter₂.2 fun q hq => ?_⟩
  obtain ⟨b, r⟩ := q
  obtain ⟨a, rfl⟩ := hs b
  have := Set.mem_iInter₂.1 hc (a, r) hq
  simpa [Metric.mem_closedBall, hd] using this

end

end Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius
