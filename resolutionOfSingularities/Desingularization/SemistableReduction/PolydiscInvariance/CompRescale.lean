import Desingularization.SemistableReduction.PolydiscInvariance.NonconstantCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem rescale_const_C (t a : K) : rescale (fun _ : σ => t) (C a) = C a := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_const_X (t : K) (j : σ) : rescale (fun _ : σ => t) (X j) = C t * X j := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_X, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem constantCoeff_rescale_const (t : K) (F : MvPowerSeries σ K) :
    constantCoeff (rescale (fun _ : σ => t) F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply]; simp

noncomputable def compRescale (q : SeriesAlgHom k K σ) (t : K) : K →ₐ[k] MvPowerSeries σ K where
  toRingHom := (rescale (fun _ => t)).comp q.toRingHom
  commutes' := by
    intro c
    show rescale (fun _ => t) (q (algebraMap k K c)) = algebraMap k (MvPowerSeries σ K) c
    rw [q.commutes, MvPowerSeries.algebraMap_apply, rescale_const_C]

theorem compRescale_apply (q : SeriesAlgHom k K σ) (t f : K) : compRescale q t f = rescale (fun _ => t) (q f) := rfl

theorem constantCoeff_compRescale (q : SeriesAlgHom k K σ) (hq : IsDeformation q) (t f : K) : constantCoeff (compRescale q t f) = f := by
  rw [compRescale_apply, constantCoeff_rescale_const]; exact hq f

theorem C_mul_X_mem_nonconstCoeffMulSubalgebra {M : Subalgebra k K} {t : K} (ht : t ∈ M) (j : σ) :
    (C t * X j : MvPowerSeries σ K) ∈ nonconstCoeffMulSubalgebra M t σ := by
  classical
  refine ⟨fun d => ?_, fun d _ => ?_⟩
  · rw [coeff_C_mul, coeff_X]; split_ifs
    · simpa using ht
    · simp
  · rw [coeff_C_mul, coeff_X]; split_ifs
    · exact ⟨1, Subalgebra.one_mem _, by simp⟩
    · exact ⟨0, Subalgebra.zero_mem _, by simp⟩

theorem adjoin_range_le_comap_compRescale (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool) (hT : TranslatesCoords q x ε X 1) (M : Subalgebra k K)
    {t : K} (ht : t ∈ M) (hxM : ∀ j, x j ∈ M) :
    Algebra.adjoin k (Set.range x) ≤ (nonconstCoeffMulSubalgebra M t σ).comap (compRescale q t) := by
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  show compRescale q t (x j) ∈ nonconstCoeffMulSubalgebra M t σ
  rw [compRescale_apply, hT j]
  have hXj : rescale (fun _ : σ => t) (C (1 : K) * X j) = C t * X j := by
    rw [map_mul, rescale_const_C, rescale_const_X, map_one, one_mul]
  split_ifs
  · rw [map_mul, map_add, map_one, hXj, rescale_const_C]
    exact Subalgebra.mul_mem _ (C_mem_nonconstCoeffMulSubalgebra t (hxM j)) (Subalgebra.add_mem _ (Subalgebra.one_mem _) (C_mul_X_mem_nonconstCoeffMulSubalgebra ht j))
  · rw [map_add, hXj, rescale_const_C]
    exact Subalgebra.add_mem _ (C_mem_nonconstCoeffMulSubalgebra t (hxM j)) (C_mul_X_mem_nonconstCoeffMulSubalgebra ht j)

theorem exists_compRescale_root_eq_add_derivative_mul (q : SeriesAlgHom k K σ) (hq : IsDeformation q) (x : σ → K) (ε : σ → Bool) (hT : TranslatesCoords q x ε X 1)
    (M : Subalgebra k K) (θ : K) (hθM : θ ∈ M) (hxM : ∀ j, x j ∈ M) (g : Polynomial K)
    (hgP : ∀ i, g.coeff i ∈ Algebra.adjoin k (Set.range x)) (hgθ : g.eval θ = 0)
    (hδ : (Polynomial.derivative g).eval θ ≠ 0) :
    ∃ Z ∈ mvPowerSeriesCoeffIn M σ, constantCoeff Z = 0 ∧
      compRescale q ((Polynomial.derivative g).eval θ ^ 2) θ = C θ + C ((Polynomial.derivative g).eval θ) * Z ∧
      (∀ m, (Polynomial.taylor (C θ) (g.map (compRescale q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).coeff m
        ∈ nonconstCoeffMulSubalgebra M ((Polynomial.derivative g).eval θ ^ 2) σ) ∧
      constantCoeff ((Polynomial.taylor (C θ) (g.map (compRescale q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).coeff 0) = 0 ∧
      constantCoeff ((Polynomial.taylor (C θ) (g.map (compRescale q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).coeff 1) =
        (Polynomial.derivative g).eval θ ∧
      (Polynomial.taylor (C θ) (g.map (compRescale q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).eval
        (C ((Polynomial.derivative g).eval θ) * Z) = 0 := by
  classical
  set δ := (Polynomial.derivative g).eval θ with hδdef
  have hPM : Algebra.adjoin k (Set.range x) ≤ M := Algebra.adjoin_le (Set.range_subset_iff.2 hxM)
  have hδM : δ ∈ M := by
    apply eval_mem_subalgebra_of_coeff_mem M _ _ hθM
    intro i
    rw [Polynomial.coeff_derivative]
    exact Subalgebra.mul_mem _ (hPM (hgP _)) (by exact_mod_cast Subalgebra.natCast_mem M (i + 1))
  set t := δ ^ 2 with htdef
  have ht : t ∈ M := Subalgebra.pow_mem _ hδM _
  set E := compRescale q t θ with hEdef
  set Z := C δ⁻¹ * (E - C θ) with hZdef
  have hE : E = C θ + C δ * Z := by
    rw [hZdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hδ, map_one, one_mul]; ring
  have hZ0 : constantCoeff Z = 0 := by
    rw [hZdef, map_mul, map_sub, hEdef, constantCoeff_compRescale q hq, constantCoeff_C, constantCoeff_C, sub_self, mul_zero]
  set G := g.map (compRescale q t : K →+* MvPowerSeries σ K) with hGdef
  have hGc : ∀ l, G.coeff l ∈ nonconstCoeffMulSubalgebra M t σ := by
    intro l
    rw [hGdef, Polynomial.coeff_map]
    exact adjoin_range_le_comap_compRescale q x ε hT M ht hxM (hgP l)
  have hGE : G.eval E = 0 := by
    have h1 : Polynomial.eval₂ (compRescale q t : K →+* MvPowerSeries σ K) ((compRescale q t : K →+* MvPowerSeries σ K) θ) g =
        (compRescale q t : K →+* MvPowerSeries σ K) (g.eval θ) := Polynomial.eval₂_hom _ _
    rw [hGdef, Polynomial.eval_map, hEdef]
    exact h1.trans (by rw [hgθ, map_zero])
  set T := Polynomial.taylor (C θ) G with hTdef
  have hTev : T.eval (C δ * Z) = 0 := by
    rw [hTdef, Polynomial.taylor_eval, add_comm, ← hE, hGE]
  have hTc : ∀ m, T.coeff m ∈ nonconstCoeffMulSubalgebra M t σ := by
    intro m
    rw [hTdef, Polynomial.taylor_coeff]
    apply eval_mem_of_coeff_mem _ _ _ (C_mem_nonconstCoeffMulSubalgebra t hθM)
    intro n
    rw [Polynomial.hasseDeriv_coeff]
    exact Subalgebra.mul_mem _ (by exact_mod_cast Subalgebra.natCast_mem _ _) (hGc _)
  have hcc : (constantCoeff : MvPowerSeries σ K →+* K).comp (compRescale q t : K →+* MvPowerSeries σ K) = RingHom.id K :=
    RingHom.ext (constantCoeff_compRescale q hq t)
  have hT0 : ∀ m, constantCoeff (T.coeff m) = (Polynomial.taylor θ g).coeff m := by
    intro m
    have : T.map (constantCoeff : MvPowerSeries σ K →+* K) = Polynomial.taylor θ g := by
      rw [hTdef, Polynomial.map_taylor, hGdef, Polynomial.map_map, hcc, Polynomial.map_id, constantCoeff_C]
    rw [← this, Polynomial.coeff_map]
  have hτ0 : (Polynomial.taylor θ g).coeff 0 = 0 := by rw [Polynomial.taylor_coeff_zero, hgθ]
  have hτ1 : (Polynomial.taylor θ g).coeff 1 = δ := by rw [Polynomial.taylor_coeff_one]
  set Q : Polynomial (MvPowerSeries σ K) := Polynomial.X -
    ∑ m ∈ Finset.range (T.natDegree + 1), Polynomial.monomial m (C (δ ^ m * δ⁻¹ ^ 2) * T.coeff m) with hQdef
  have hQc : ∀ m, Q.coeff m = Polynomial.X.coeff m - C (δ ^ m * δ⁻¹ ^ 2) * T.coeff m := by
    intro m
    rw [hQdef, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    by_cases hm : m ∈ Finset.range (T.natDegree + 1)
    · rw [if_pos hm]
    · rw [if_neg hm, Polynomial.coeff_eq_zero_of_natDegree_lt (p := T) (by rw [Finset.mem_range] at hm; omega),
        mul_zero]
  have hQev : Q.eval Z = Z := by
    have : ∑ m ∈ Finset.range (T.natDegree + 1), C (δ ^ m * δ⁻¹ ^ 2) * T.coeff m * Z ^ m =
        C (δ⁻¹ ^ 2) * T.eval (C δ * Z) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_mul, map_pow, map_pow]
      have key : ∀ (a b c W : MvPowerSeries σ K), a ^ m * b ^ 2 * c * W ^ m = b ^ 2 * (c * (a * W) ^ m) := by
        intros; ring
      exact key _ _ _ _
    rw [hQdef, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [this, hTev, mul_zero, sub_zero]
  have hdv : ∀ m d, d ≠ 0 → IsMulOfMem M t (coeff d (T.coeff m)) := fun m d hd => (hTc m).2 d hd
  refine ⟨Z, ?_, hZ0, hE, hTc, by rw [hT0, hτ0], by rw [hT0, hτ1], hTev⟩
  apply mem_mvPowerSeriesCoeffIn_of_eval_eq_self M Q Z _ _ hZ0 hQev
  · intro m
    rw [hQc]
    rcases m with _ | _ | m
    · intro d
      rw [Polynomial.coeff_X_zero, zero_sub, map_neg, coeff_C_mul]
      refine Subalgebra.neg_mem _ ?_
      by_cases hd : d = 0
      · subst hd; rw [coeff_zero_eq_constantCoeff_apply, hT0, hτ0, mul_zero]; exact Subalgebra.zero_mem _
      · obtain ⟨a, ha, hae⟩ := hdv 0 d hd
        rw [hae, htdef]
        have : δ ^ 0 * δ⁻¹ ^ 2 * (δ ^ 2 * a) = a := by field_simp
        rw [this]; exact ha
    · intro d
      rw [Polynomial.coeff_X_one, map_sub, coeff_one, coeff_C_mul]
      by_cases hd : d = 0
      · subst hd; rw [coeff_zero_eq_constantCoeff_apply, hT0, hτ1, if_pos rfl]
        have : (1 : K) - δ ^ (0 + 1) * δ⁻¹ ^ 2 * δ = 0 := by field_simp; ring
        rw [this]; exact Subalgebra.zero_mem _
      · obtain ⟨a, ha, hae⟩ := hdv 1 d hd
        rw [if_neg hd, hae, htdef]
        have : (0 : K) - δ ^ (0 + 1) * δ⁻¹ ^ 2 * (δ ^ 2 * a) = -(δ * a) := by field_simp; ring
        rw [this]; exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ hδM ha)
    · intro d
      rw [Polynomial.coeff_X, if_neg (by omega), zero_sub, map_neg, coeff_C_mul]
      have : δ ^ (m + 1 + 1) * δ⁻¹ ^ 2 = δ ^ m := by field_simp; ring
      rw [this]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hδM _) ((hTc _).1 d))
  · rw [hQc, Polynomial.coeff_X_one, map_sub, map_one, map_mul, constantCoeff_C, hT0, hτ1]
    field_simp; ring

theorem C_mul_mem_nonconstCoeffMulSubalgebra {M : Subalgebra k K} {c : K} (hc : c ∈ M) {Z : MvPowerSeries σ K} (hZ : Z ∈ mvPowerSeriesCoeffIn M σ) :
    C c * Z ∈ nonconstCoeffMulSubalgebra M c σ :=
  ⟨fun d => by rw [coeff_C_mul]; exact Subalgebra.mul_mem _ hc (hZ d),
    fun d _ => by rw [coeff_C_mul]; exact ⟨_, hZ d, rfl⟩⟩

theorem adjoin_root_le_comap_compRescale_derivative_sq (q : SeriesAlgHom k K σ) (hq : IsDeformation q) (x : σ → K) (ε : σ → Bool) (hT : TranslatesCoords q x ε X 1)
    (θ : K) (g : Polynomial K) (hgP : ∀ i, g.coeff i ∈ Algebra.adjoin k (Set.range x)) (hgθ : g.eval θ = 0)
    (hδ : (Polynomial.derivative g).eval θ ≠ 0) :
    Algebra.adjoin k (insert θ (Set.range x)) ≤
      (nonconstCoeffMulSubalgebra (Algebra.adjoin k (insert θ (Set.range x))) ((Polynomial.derivative g).eval θ) σ).comap
        (compRescale q ((Polynomial.derivative g).eval θ ^ 2)) := by
  set B := Algebra.adjoin k (insert θ (Set.range x)) with hB
  have hθB : θ ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxB : ∀ j, x j ∈ B := fun j => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hPB : Algebra.adjoin k (Set.range x) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 hxB)
  set δ := (Polynomial.derivative g).eval θ
  have hδB : δ ∈ B := by
    apply eval_mem_subalgebra_of_coeff_mem B _ _ hθB
    intro i
    rw [Polynomial.coeff_derivative]
    exact Subalgebra.mul_mem _ (hPB (hgP _)) (by exact_mod_cast Subalgebra.natCast_mem B (i + 1))
  obtain ⟨Z, hZ, -, hE, -⟩ := exists_compRescale_root_eq_add_derivative_mul q hq x ε hT B θ hθB hxB g hgP hgθ hδ
  apply Algebra.adjoin_le
  intro z hz
  rcases hz with rfl | ⟨j, rfl⟩
  · show compRescale q (δ ^ 2) z ∈ nonconstCoeffMulSubalgebra B δ σ
    rw [hE]
    exact Subalgebra.add_mem _ (C_mem_nonconstCoeffMulSubalgebra δ hθB) (C_mul_mem_nonconstCoeffMulSubalgebra hδB hZ)
  · have h1 : compRescale q (δ ^ 2) (x j) ∈ nonconstCoeffMulSubalgebra B (δ ^ 2) σ :=
      adjoin_range_le_comap_compRescale q x ε hT B (Subalgebra.pow_mem _ hδB 2) hxB (Algebra.subset_adjoin ⟨j, rfl⟩)
    exact nonconstCoeffMulSubalgebra_mul_le (c := δ) (e := δ) hδB (by rw [← sq]; exact h1)

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
