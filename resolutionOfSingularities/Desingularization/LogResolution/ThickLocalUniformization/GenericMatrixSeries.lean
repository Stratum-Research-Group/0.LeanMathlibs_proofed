import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPolynomial Matrix

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {κ : Type u} [Field κ] {s n k : ℕ} (e : Fin s × Fin n × Fin n ≃ Fin k)

noncomputable def genericMatrix (κ : Type u) [Field κ] (e : Fin s × Fin n × Fin n ≃ Fin k) (i : Fin s) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ) := fun J L => X (e (i, J, L))

noncomputable def genericMonomialOfList (κ : Type u) [Field κ] (e : Fin s × Fin n × Fin n ≃ Fin k) (d : Fin s →₀ ℕ) (l : List (Fin s)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ) := (l.map fun i => genericMatrix κ e i ^ d i).prod

noncomputable def genericMonomial (κ : Type u) [Field κ] (e : Fin s × Fin n × Fin n ≃ Fin k) (d : Fin s →₀ ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ) := genericMonomialOfList κ e d (List.finRange s)

def IsHomogeneousMatrix (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ)) (a : ℕ) : Prop := ∀ J L, (M J L).IsHomogeneous a

theorem isHomogeneousMatrix_one : IsHomogeneousMatrix (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ)) 0 := by
  intro J L
  rw [Matrix.one_apply]
  split_ifs
  · exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _

theorem isHomogeneousMatrix_mul {M N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin k) κ)} {a b : ℕ} (hM : IsHomogeneousMatrix M a) (hN : IsHomogeneousMatrix N b) :
    IsHomogeneousMatrix (M * N) (a + b) := by
  intro J L
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun K _ => (hM J K).mul (hN K L)

theorem isHomogeneousMatrix_genericMatrix_pow (i : Fin s) (a : ℕ) : IsHomogeneousMatrix (genericMatrix κ e i ^ a) a := by
  induction a with
  | zero => rw [pow_zero]; exact isHomogeneousMatrix_one
  | succ a ih => rw [pow_succ]; exact isHomogeneousMatrix_mul ih fun J L => isHomogeneous_X _ _

theorem isHomogeneousMatrix_genericMonomialOfList (d : Fin s →₀ ℕ) (l : List (Fin s)) : IsHomogeneousMatrix (genericMonomialOfList κ e d l) ((l.map d).sum) := by
  induction l with
  | nil => exact isHomogeneousMatrix_one
  | cons i l ih =>
    simp only [genericMonomialOfList, List.map_cons, List.prod_cons, List.sum_cons]
    exact isHomogeneousMatrix_mul (isHomogeneousMatrix_genericMatrix_pow e i _) ih

theorem isHomogeneousMatrix_genericMonomial (d : Fin s →₀ ℕ) : IsHomogeneousMatrix (genericMonomial κ e d) (∑ i, d i) := by
  rw [Fin.sum_univ_def]; exact isHomogeneousMatrix_genericMonomialOfList e d _

theorem genericMonomialOfList_eq_one_of_forall_eq_zero (d : Fin s →₀ ℕ) (l : List (Fin s)) (h : ∀ i ∈ l, d i = 0) : genericMonomialOfList κ e d l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at this ⊢
    rw [this, h i List.mem_cons_self, pow_zero, one_mul]

theorem genericMonomialOfList_single (i : Fin s) (l : List (Fin s)) (hl : l.Nodup) (hi : i ∈ l) :
    genericMonomialOfList κ e (Finsupp.single i 1) l = genericMatrix κ e i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have hn := List.nodup_cons.1 hl
    by_cases hj : j = i
    · subst hj
      have := genericMonomialOfList_eq_one_of_forall_eq_zero (κ := κ) e (Finsupp.single j 1) l fun a ha =>
        Finsupp.single_eq_of_ne (fun h => hn.1 (h ▸ ha))
      simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at this ⊢
      rw [this]; simp
    · have hi' : i ∈ l := (List.mem_cons.1 hi).resolve_left (Ne.symm hj)
      have := ih hn.2 hi'
      simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at this ⊢
      rw [this, Finsupp.single_eq_of_ne hj, pow_zero, one_mul]

noncomputable def matrixEntrySeries (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) : MvPowerSeries (Fin k) κ := fun D =>
  ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) (∑ q, D q), φ d * coeff D (genericMonomial κ e d J L)

theorem mem_finsuppAntidiag_univ_iff (N : ℕ) (d : Fin s →₀ ℕ) :
    d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) N ↔ ∑ i, d i = N := by
  simp [Finset.mem_finsuppAntidiag]

theorem matrixEntrySeries_zero (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) : matrixEntrySeries e φ J L 0 = if J = L then φ 0 else 0 := by
  unfold matrixEntrySeries
  rw [Finset.sum_eq_single 0]
  · rw [genericMonomial, genericMonomialOfList_eq_one_of_forall_eq_zero e 0 _ (fun _ _ => rfl), Matrix.one_apply]
    split_ifs <;> simp
  · intro d hd h0
    rw [mem_finsuppAntidiag_univ_iff] at hd
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
    exact absurd (Finsupp.ext fun i => (Finset.sum_eq_zero_iff.1 hd) i (Finset.mem_univ i)) h0
  · intro h; exact absurd ((mem_finsuppAntidiag_univ_iff _ _).2 (by simp)) h

theorem finsuppAntidiag_univ_one : Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) 1 =
    Finset.univ.image fun i : Fin s => Finsupp.single i 1 := by
  ext d
  rw [mem_finsuppAntidiag_univ_iff, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => d i) (by omega)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have h2 := Finset.add_sum_erase Finset.univ (fun j => d j) (Finset.mem_univ i)
    have h3 : ∑ j ∈ Finset.univ.erase i, d j = 0 := by omega
    ext j
    by_cases hj : j = i
    · subst hj; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hj]
      exact ((Finset.sum_eq_zero_iff.1 h3) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)).symm
  · rintro ⟨i, -, rfl⟩
    simp [Finsupp.single_apply]

theorem matrixEntrySeries_single (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) (q : Fin k) :
    matrixEntrySeries e φ J L (Finsupp.single q 1) = ∑ i, if e (i, J, L) = q then φ (Finsupp.single i 1) else 0 := by
  unfold matrixEntrySeries
  have h1 : ∑ q', (Finsupp.single q 1 : Fin k →₀ ℕ) q' = 1 := by simp [Finsupp.single_apply]
  rw [h1, finsuppAntidiag_univ_one, Finset.sum_image (fun a _ b _ h => Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [genericMonomial, genericMonomialOfList_single e i _ (List.nodup_finRange s) (List.mem_finRange i), genericMatrix, coeff_X']
  simp only [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  split_ifs <;> simp

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

omit [IsUltrametricDist F] [CompleteSpace F] in
theorem eval_genericMonomialOfList_mulVec_eq_smul (α : κ →+* F) (w : Fin k → F) (β : Fin n → F) (z : Fin s → F)
    (h : ∀ i J, ∑ L, w (e (i, J, L)) * β L = z i * β J) (d : Fin s →₀ ℕ) (l : List (Fin s)) :
    (eval₂Hom α w).mapMatrix (genericMonomialOfList κ e d l) *ᵥ β = (l.map fun i => z i ^ d i).prod • β := by
  have h1 : ∀ i, (eval₂Hom α w).mapMatrix (genericMatrix κ e i) *ᵥ β = z i • β := fun i => by
    funext J
    simpa [Matrix.mulVec, dotProduct, genericMatrix] using h i J
  have h2 : ∀ i a, (eval₂Hom α w).mapMatrix (genericMatrix κ e i ^ a) *ᵥ β = z i ^ a • β := fun i a => by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  induction l with
  | nil => simp [genericMonomialOfList]
  | cons i l ih =>
    simp only [genericMonomialOfList, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h2, smul_smul, mul_comm]

theorem hasSum_eval_genericMonomial_matrixEntrySeries (α : κ →+* F) (hα : ∀ c, ‖α c‖ ≤ 1) (φ : MvPowerSeries (Fin s) κ) (J L : Fin n) (w : Fin k → F)
    (hw : ∀ q, ‖w q‖ < 1) :
    HasSum (fun d : Fin s →₀ ℕ => α (φ d) * eval₂ α w (genericMonomial κ e d J L))
      (∑' D : Fin k →₀ ℕ, α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) := by
  classical
  let a : (Fin s →₀ ℕ) × (Fin k →₀ ℕ) → F := fun x =>
    α (φ x.1) * (α (coeff x.2 (genericMonomial κ e x.1 J L)) * ∏ q, w q ^ x.2 q)
  have hz : ∀ x : (Fin s →₀ ℕ) × (Fin k →₀ ℕ), ∑ i, x.1 i ≠ ∑ q, x.2 q → a x = 0 := fun x hx => by
    have : coeff x.2 (genericMonomial κ e x.1 J L) = 0 :=
      (isHomogeneousMatrix_genericMonomial e x.1 J L).coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; exact Ne.symm hx)
    simp [a, this]
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ q, ‖w q‖ ≤ θ :=
    ⟨‖w‖, norm_nonneg _, (pi_norm_lt_iff one_pos).2 hw, norm_le_pi_norm w⟩
  have hb : ∀ x, ‖a x‖ ≤ θ ^ (∑ q, x.2 q) := fun x => by
    simp only [a, norm_mul, norm_prod, norm_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    have : ∏ q, ‖w q‖ ^ x.2 q ≤ ∏ q, θ ^ x.2 q :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hθ q) _
    calc _ ≤ 1 * (1 * ∏ q, θ ^ x.2 q) := by gcongr <;> first | exact hα _ | exact this
      _ = _ := by ring
  have hfin : ∀ (m N : ℕ), {d : Fin m →₀ ℕ | ∑ i, d i ≤ N}.Finite := fun m N => by
    refine (Finsupp.finite_of_degree_le (σ := Fin m) N).subset fun d hd => ?_
    simpa [Finsupp.degree_eq_sum] using hd
  have hs : Summable a := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hθ1
    rw [Filter.eventually_cofinite]
    refine ((hfin s N).prod (hfin k N)).subset fun x hx => ?_
    simp only [Set.mem_setOf_eq, dist_zero_right, not_lt] at hx
    have h2 : ∑ q, x.2 q ≤ N := by
      by_contra hc
      exact absurd (hx.trans ((hb x).trans (pow_le_pow_of_le_one hθ0 hθ1.le (by omega)))) (not_le.2 hN)
    have h1 : ∑ i, x.1 i = ∑ q, x.2 q := by
      by_contra hc
      rw [hz x hc, norm_zero] at hx
      exact absurd hε (not_lt.2 hx)
    exact ⟨h1.le.trans h2, h2⟩
  have hA : HasSum (fun d : Fin s →₀ ℕ => α (φ d) * eval₂ α w (genericMonomial κ e d J L)) (∑' x, a x) := by
    refine hs.hasSum.prod_fiberwise fun d => ?_
    rw [eval₂_eq', Finset.mul_sum]
    refine hasSum_sum_of_ne_finset_zero fun D hD => ?_
    simp [a, notMem_support_iff.1 hD]
  have hB : HasSum (fun D : Fin k →₀ ℕ => α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) (∑' x, a x) := by
    have h' : HasSum (a ∘ Equiv.prodComm _ _) (∑' x, a x) := (Equiv.hasSum_iff _).2 hs.hasSum
    refine h'.prod_fiberwise fun D => ?_
    have : α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q =
        ∑ d ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) (∑ q, D q), a (d, D) := by
      simp only [matrixEntrySeries, map_sum, map_mul, Finset.sum_mul, a, mul_assoc]
    rw [this]
    exact hasSum_sum_of_ne_finset_zero fun d hd => hz (d, D) (by rwa [mem_finsuppAntidiag_univ_iff] at hd)
  rw [hB.tsum_eq]; exact hA

theorem sum_matrixEntrySeries_eq_tsum_of_eigenvector (α : κ →+* F) (hα : ∀ c, ‖α c‖ ≤ 1) (φ : MvPowerSeries (Fin s) κ) (w : Fin k → F)
    (hw : ∀ q, ‖w q‖ < 1) (β : Fin n → F) (z : Fin s → F) (h : ∀ i J, ∑ L, w (e (i, J, L)) * β L = z i * β J)
    (c : Fin n → F) (hc : ∑ J, c J * β J = 1) :
    ∑ J, ∑ L, c J * (∑' D : Fin k →₀ ℕ, α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) * β L =
      ∑' d : Fin s →₀ ℕ, α (φ d) * ∏ i, z i ^ d i := by
  have h1 : HasSum (fun d : Fin s →₀ ℕ => ∑ J, ∑ L, c J * (α (φ d) * eval₂ α w (genericMonomial κ e d J L)) * β L)
      (∑ J, ∑ L, c J * (∑' D : Fin k →₀ ℕ, α (matrixEntrySeries e φ J L D) * ∏ q, w q ^ D q) * β L) :=
    hasSum_sum fun J _ => hasSum_sum fun L _ => ((hasSum_eval_genericMonomial_matrixEntrySeries e α hα φ J L w hw).mul_left _).mul_right _
  rw [← h1.tsum_eq]
  congr 1
  funext d
  have h2 := eval_genericMonomialOfList_mulVec_eq_smul e α w β z h d (List.finRange s)
  rw [← Fin.prod_univ_def] at h2
  have h3 : ∀ J, ∑ L, eval₂ α w (genericMonomial κ e d J L) * β L = (∏ i, z i ^ d i) * β J := fun J => by
    simpa [Matrix.mulVec, dotProduct, genericMonomial] using congrFun h2 J
  calc _ = ∑ J, c J * α (φ d) * ∑ L, eval₂ α w (genericMonomial κ e d J L) * β L := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ => by ring
    _ = α (φ d) * (∏ i, z i ^ d i) * ∑ J, c J * β J := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by rw [h3]; ring
    _ = _ := by rw [hc, mul_one]
end

end Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential
