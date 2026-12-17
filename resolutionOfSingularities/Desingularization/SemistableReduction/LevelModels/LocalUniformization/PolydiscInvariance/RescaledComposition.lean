import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PowerSeriesCoefficientSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem rescale_C (t a : K) : rescale (fun _ : σ => t) (C a) = C a := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X (t : K) (j : σ) : rescale (fun _ : σ => t) (X j) = C t * X j := by
  classical
  ext d
  rw [coeff_rescale_const, coeff_X, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem constantCoeff_rescale (t : K) (F : MvPowerSeries σ K) :
    constantCoeff (rescale (fun _ : σ => t) F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_const, coeff_zero_eq_constantCoeff_apply]; simp

noncomputable def rescaleComp (q : PowerSeriesHom vk K σ) (t : K) : K →ₐ[k] MvPowerSeries σ K where
  toRingHom := (rescale (fun _ => t)).comp q.toRingHom
  commutes' := by
    intro c
    show rescale (fun _ => t) (q (algebraMap k K c)) = algebraMap k (MvPowerSeries σ K) c
    rw [q.commutes, MvPowerSeries.algebraMap_apply, rescale_C]

theorem rescaleComp_apply (q : PowerSeriesHom vk K σ) (t f : K) : rescaleComp q t f = rescale (fun _ => t) (q f) := rfl

theorem constantCoeff_rescaleComp (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (t f : K) : constantCoeff (rescaleComp q t f) = f := by
  rw [rescaleComp_apply, constantCoeff_rescale]; exact hq f

theorem adjoin_le_comap_rescaleComp (q : PowerSeriesHom vk K σ) (Sg : Set K) (hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg)) (M : Subalgebra vk.integer K)
    {t : K} (ht : t ∈ M) (hxM : ∀ f ∈ Sg, f ∈ M) :
    Algebra.adjoin vk.integer Sg ≤ (mvPowerSeriesNonconstCoeffsMul M t σ).comap ((rescaleComp q t).restrictScalars vk.integer) := by
  have hPM : Algebra.adjoin vk.integer Sg ≤ M := Algebra.adjoin_le hxM
  intro f hf
  show rescaleComp q t f ∈ mvPowerSeriesNonconstCoeffsMul M t σ
  rw [rescaleComp_apply]
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · rw [coeff_rescale_const]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) (hPM (hT f hf d))
  · rw [coeff_rescale_const]
    have hdeg : Finsupp.degree d ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
    obtain ⟨n, hn⟩ : ∃ n, Finsupp.degree d = n + 1 := ⟨Finsupp.degree d - 1, by omega⟩
    exact ⟨t ^ n * coeff d (q f), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) (hPM (hT f hf d)), by rw [hn]; ring⟩

theorem exists_rescaleComp_root_eq_add_C_derivative_mul (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (Sg : Set K) (hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg))
    (M : Subalgebra vk.integer K) (θ : K) (hθM : θ ∈ M) (hxM : ∀ f ∈ Sg, f ∈ M) (g : Polynomial K)
    (hgP : ∀ i, g.coeff i ∈ Algebra.adjoin vk.integer Sg) (hgθ : g.eval θ = 0)
    (hδ : (Polynomial.derivative g).eval θ ≠ 0) :
    ∃ Z ∈ mvPowerSeriesCoeffsIn M σ, constantCoeff Z = 0 ∧
      rescaleComp q ((Polynomial.derivative g).eval θ ^ 2) θ = C θ + C ((Polynomial.derivative g).eval θ) * Z ∧
      (∀ m, (Polynomial.taylor (C θ) (g.map (rescaleComp q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).coeff m
        ∈ mvPowerSeriesNonconstCoeffsMul M ((Polynomial.derivative g).eval θ ^ 2) σ) ∧
      constantCoeff ((Polynomial.taylor (C θ) (g.map (rescaleComp q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).coeff 0) = 0 ∧
      constantCoeff ((Polynomial.taylor (C θ) (g.map (rescaleComp q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).coeff 1) =
        (Polynomial.derivative g).eval θ ∧
      (Polynomial.taylor (C θ) (g.map (rescaleComp q ((Polynomial.derivative g).eval θ ^ 2) : K →+* MvPowerSeries σ K))).eval
        (C ((Polynomial.derivative g).eval θ) * Z) = 0 := by
  classical
  set δ := (Polynomial.derivative g).eval θ with hδdef
  have hPM : Algebra.adjoin vk.integer Sg ≤ M := Algebra.adjoin_le (hxM)
  have hδM : δ ∈ M := by
    apply eval_mem_subalgebra_of_coeff_mem M _ _ hθM
    intro i
    rw [Polynomial.coeff_derivative]
    exact Subalgebra.mul_mem _ (hPM (hgP _)) (by exact_mod_cast Subalgebra.natCast_mem M (i + 1))
  set t := δ ^ 2 with htdef
  have ht : t ∈ M := Subalgebra.pow_mem _ hδM _
  set E := rescaleComp q t θ with hEdef
  set Z := C δ⁻¹ * (E - C θ) with hZdef
  have hE : E = C θ + C δ * Z := by
    rw [hZdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hδ, map_one, one_mul]; ring
  have hZ0 : constantCoeff Z = 0 := by
    rw [hZdef, map_mul, map_sub, hEdef, constantCoeff_rescaleComp q hq, constantCoeff_C, constantCoeff_C, sub_self, mul_zero]
  set G := g.map (rescaleComp q t : K →+* MvPowerSeries σ K) with hGdef
  have hGc : ∀ l, G.coeff l ∈ mvPowerSeriesNonconstCoeffsMul M t σ := by
    intro l
    rw [hGdef, Polynomial.coeff_map]
    exact adjoin_le_comap_rescaleComp q Sg hT M ht hxM (hgP l)
  have hGE : G.eval E = 0 := by
    have h1 : Polynomial.eval₂ (rescaleComp q t : K →+* MvPowerSeries σ K) ((rescaleComp q t : K →+* MvPowerSeries σ K) θ) g =
        (rescaleComp q t : K →+* MvPowerSeries σ K) (g.eval θ) := Polynomial.eval₂_hom _ _
    rw [hGdef, Polynomial.eval_map, hEdef]
    exact h1.trans (by rw [hgθ, map_zero])
  set T := Polynomial.taylor (C θ) G with hTdef
  have hTev : T.eval (C δ * Z) = 0 := by
    rw [hTdef, Polynomial.taylor_eval, add_comm, ← hE, hGE]
  have hTc : ∀ m, T.coeff m ∈ mvPowerSeriesNonconstCoeffsMul M t σ := by
    intro m
    rw [hTdef, Polynomial.taylor_coeff]
    apply eval_mem_of_coeff_mem _ _ _ (C_mem_mvPowerSeriesNonconstCoeffsMul t hθM)
    intro n
    rw [Polynomial.hasseDeriv_coeff]
    exact Subalgebra.mul_mem _ (by exact_mod_cast Subalgebra.natCast_mem _ _) (hGc _)
  have hcc : (constantCoeff : MvPowerSeries σ K →+* K).comp (rescaleComp q t : K →+* MvPowerSeries σ K) = RingHom.id K :=
    RingHom.ext (constantCoeff_rescaleComp q hq t)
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
  apply mem_mvPowerSeriesCoeffsIn_of_eval_eq_self M Q Z _ _ hZ0 hQev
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

theorem C_mul_mem_mvPowerSeriesNonconstCoeffsMul {M : Subalgebra vk.integer K} {c : K} (hc : c ∈ M) {Z : MvPowerSeries σ K} (hZ : Z ∈ mvPowerSeriesCoeffsIn M σ) :
    C c * Z ∈ mvPowerSeriesNonconstCoeffsMul M c σ :=
  ⟨fun d => by rw [coeff_C_mul]; exact Subalgebra.mul_mem _ hc (hZ d),
    fun d _ => by rw [coeff_C_mul]; exact ⟨_, hZ d, rfl⟩⟩

theorem adjoin_insert_root_le_comap_rescaleComp_derivative_sq (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (Sg : Set K) (hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg))
    (θ : K) (g : Polynomial K) (hgP : ∀ i, g.coeff i ∈ Algebra.adjoin vk.integer Sg) (hgθ : g.eval θ = 0)
    (hδ : (Polynomial.derivative g).eval θ ≠ 0) :
    Algebra.adjoin vk.integer (insert θ Sg) ≤
      (mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (insert θ Sg)) ((Polynomial.derivative g).eval θ) σ).comap
        ((rescaleComp q ((Polynomial.derivative g).eval θ ^ 2)).restrictScalars vk.integer) := by
  set B := Algebra.adjoin vk.integer (insert θ Sg) with hB
  have hθB : θ ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxB : ∀ f ∈ Sg, f ∈ B := fun f hf => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hf)
  have hPB : Algebra.adjoin vk.integer Sg ≤ B := Algebra.adjoin_le (hxB)
  set δ := (Polynomial.derivative g).eval θ
  have hδB : δ ∈ B := by
    apply eval_mem_subalgebra_of_coeff_mem B _ _ hθB
    intro i
    rw [Polynomial.coeff_derivative]
    exact Subalgebra.mul_mem _ (hPB (hgP _)) (by exact_mod_cast Subalgebra.natCast_mem B (i + 1))
  obtain ⟨Z, hZ, -, hE, -⟩ := exists_rescaleComp_root_eq_add_C_derivative_mul q hq Sg hT B θ hθB hxB g hgP hgθ hδ
  apply Algebra.adjoin_le
  intro z hz
  rcases hz with rfl | hz
  · show rescaleComp q (δ ^ 2) z ∈ mvPowerSeriesNonconstCoeffsMul B δ σ
    rw [hE]
    exact Subalgebra.add_mem _ (C_mem_mvPowerSeriesNonconstCoeffsMul δ hθB) (C_mul_mem_mvPowerSeriesNonconstCoeffsMul hδB hZ)
  · have h1 : rescaleComp q (δ ^ 2) z ∈ mvPowerSeriesNonconstCoeffsMul B (δ ^ 2) σ :=
      adjoin_le_comap_rescaleComp q Sg hT B (Subalgebra.pow_mem _ hδB 2) hxB (Algebra.subset_adjoin hz)
    exact mvPowerSeriesNonconstCoeffsMul_mul_le (c := δ) (e := δ) hδB (by rw [← sq]; exact h1)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
