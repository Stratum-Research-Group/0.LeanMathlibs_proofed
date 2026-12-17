import Desingularization.SemistableReduction.PolydiscInvariance.CompRescale
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem rescale_const_mul (a b : K) (F : MvPowerSeries σ K) :
    rescale (fun _ => a * b) F = rescale (fun _ => b) (rescale (fun _ => a) F) := by
  ext d; simp only [coeff_rescale_const, mul_pow]; ring

theorem compRescale_mul (q : SeriesAlgHom k K σ) (a b f : K) : compRescale q (a * b) f = rescale (fun _ => b) (compRescale q a f) := by
  rw [compRescale_apply, compRescale_apply, rescale_const_mul]

theorem mvPowerSeriesCoeffIn_mono {M M' : Subalgebra k K} (h : M ≤ M') : mvPowerSeriesCoeffIn M σ ≤ mvPowerSeriesCoeffIn M' σ :=
  fun _ hF d => h (hF d)

structure SimpleRootPresentation (x : σ → K) (θ : K) (g : Polynomial K) (h h' : K) : Prop where
  chartGerm : g.Monic
  gP : ∀ i, g.coeff i ∈ Algebra.adjoin k (Set.range x)
  gθ : g.eval θ = 0
  h0 : h ≠ 0
  h'B : h' ∈ Algebra.adjoin k (insert θ (Set.range x))
  hh : h = h' * (Polynomial.derivative g).eval θ

theorem SimpleRootPresentation.derivative_eval_ne_zero {x : σ → K} {θ : K} {g : Polynomial K} {h h' : K} (D : SimpleRootPresentation (k := k) x θ g h h') :
    (Polynomial.derivative g).eval θ ≠ 0 := by
  intro h0; exact D.h0 (by rw [D.hh, h0, mul_zero])

theorem SimpleRootPresentation.mem_adjoin {x : σ → K} {θ : K} {g : Polynomial K} {h h' : K} (D : SimpleRootPresentation (k := k) x θ g h h') :
    h ∈ Algebra.adjoin k (insert θ (Set.range x)) := by
  rw [D.hh]
  refine Subalgebra.mul_mem _ D.h'B ?_
  have hθB : θ ∈ Algebra.adjoin k (insert θ (Set.range x)) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  apply eval_mem_subalgebra_of_coeff_mem _ _ _ hθB
  intro i
  rw [Polynomial.coeff_derivative]
  have hPB : Algebra.adjoin k (Set.range x) ≤ Algebra.adjoin k (insert θ (Set.range x)) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  exact Subalgebra.mul_mem _ (hPB (D.gP _)) (by exact_mod_cast Subalgebra.natCast_mem _ (i + 1))

theorem adjoin_root_le_comap_compRescale_pow (q : SeriesAlgHom k K σ) (hq : IsDeformation q) (x : σ → K) (ε : σ → Bool) (hT : TranslatesCoords q x ε X 1)
    {θ : K} {g : Polynomial K} {h h' : K} (D : SimpleRootPresentation (k := k) x θ g h h') (N : ℕ) (hN : 2 ≤ N) :
    Algebra.adjoin k (insert θ (Set.range x)) ≤
      (nonconstCoeffMulSubalgebra (Algebra.adjoin k (insert θ (Set.range x))) (h ^ (N - 1)) σ).comap (compRescale q (h ^ N)) := by
  set B := Algebra.adjoin k (insert θ (Set.range x))
  set δ := (Polynomial.derivative g).eval θ
  intro a ha
  have h1 := adjoin_root_le_comap_compRescale_derivative_sq q hq x ε hT θ g D.gP D.gθ D.derivative_eval_ne_zero ha
  have hhN : h ^ N = δ ^ 2 * (h ^ (N - 2) * h' ^ 2) := by
    rw [D.hh]
    have : N = (N - 2) + 2 := by omega
    rw [this, mul_pow, pow_add]; simp only [Nat.add_sub_cancel]; ring
  have ht' : h ^ (N - 2) * h' ^ 2 ∈ B :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ D.mem_adjoin _) (Subalgebra.pow_mem _ D.h'B _)
  show compRescale q (h ^ N) a ∈ nonconstCoeffMulSubalgebra B (h ^ (N - 1)) σ
  rw [hhN, compRescale_mul]
  have h2 := rescale_mem_nonconstCoeffMulSubalgebra_mul ht' h1
  have h3 : δ * (h ^ (N - 2) * h' ^ 2) = h ^ (N - 1) * h' := by
    rw [D.hh]
    have : N - 1 = (N - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [h3] at h2
  exact nonconstCoeffMulSubalgebra_mul_le D.h'B h2

theorem C_inv_mul_mem_nonconstCoeffMulSubalgebra {M : Subalgebra k K} {c a : K} (hc : c ∈ M) (ha : a ≠ 0) {F : MvPowerSeries σ K}
    (hF : F ∈ nonconstCoeffMulSubalgebra M (c * a) σ) (h0 : constantCoeff F = a) :
    C a⁻¹ * F ∈ nonconstCoeffMulSubalgebra M c σ ∧ constantCoeff (C a⁻¹ * F) = 1 := by
  refine ⟨⟨fun d => ?_, fun d hd => ?_⟩, by rw [map_mul, constantCoeff_C, h0, inv_mul_cancel₀ ha]⟩
  · by_cases hd : d = 0
    · subst hd; rw [coeff_C_mul, coeff_zero_eq_constantCoeff_apply, h0, inv_mul_cancel₀ ha]
      exact Subalgebra.one_mem _
    · obtain ⟨b, hb, hbe⟩ := hF.2 d hd
      rw [coeff_C_mul, hbe]
      have : a⁻¹ * (c * a * b) = c * b := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ hc hb
  · obtain ⟨b, hb, hbe⟩ := hF.2 d hd
    rw [coeff_C_mul, hbe]
    exact ⟨b, hb, by field_simp⟩

theorem exists_compRescale_eq_mul_add_of_pow_mul_mem (q : SeriesAlgHom k K σ) (hq : IsDeformation q) (x : σ → K) (ε : σ → Bool) (hT : TranslatesCoords q x ε X 1)
    {θ : K} {g : Polynomial K} {h h' : K} (D : SimpleRootPresentation (k := k) x θ g h h') (N : ℕ) (hN : 2 ≤ N)
    (f : K) (m : ℕ) (hmN : m + 1 ≤ N) (hf : h ^ m * f ∈ Algebra.adjoin k (insert θ (Set.range x))) :
    ∃ V ∈ mvPowerSeriesCoeffIn (Algebra.adjoin k (insert θ (Set.range x))) σ,
      ∃ R ∈ mvPowerSeriesCoeffIn (Algebra.adjoin k (insert θ (Set.range x))) σ, compRescale q (h ^ N) f = V * (C f + R) := by
  classical
  set B := Algebra.adjoin k (insert θ (Set.range x))
  set φ := compRescale q (h ^ N)
  have hKB := adjoin_root_le_comap_compRescale_pow q hq x ε hT D N hN
  have hh1 : φ h ∈ nonconstCoeffMulSubalgebra B (h ^ (N - 2) * h) σ := by
    have : h ^ (N - 2) * h = h ^ (N - 1) := by rw [← pow_succ]; congr 1; omega
    rw [this]; exact hKB D.mem_adjoin
  obtain ⟨hU, hU1⟩ := C_inv_mul_mem_nonconstCoeffMulSubalgebra (Subalgebra.pow_mem _ D.mem_adjoin _) D.h0 hh1 (constantCoeff_compRescale q hq _ h)
  set U := C h⁻¹ * φ h with hUdef
  obtain ⟨hUi, hUU⟩ := inv_mem_nonconstCoeffMulSubalgebra_and_mul_inv hU hU1
  set a := h ^ m * f with hadef
  have ha := hKB hf
  change φ a ∈ nonconstCoeffMulSubalgebra B (h ^ (N - 1)) σ at ha
  set R := C (h⁻¹ ^ m) * (φ a - C a) with hRdef
  have hR : R ∈ mvPowerSeriesCoeffIn B σ := by
    intro d
    rw [hRdef, coeff_C_mul, map_sub]
    by_cases hd : d = 0
    · subst hd; rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_compRescale q hq,
        constantCoeff_C, sub_self, mul_zero]; exact Subalgebra.zero_mem _
    · rw [coeff_C, if_neg hd, sub_zero]
      obtain ⟨b, hb, hbe⟩ := ha.2 d hd
      rw [hbe]
      have : h⁻¹ ^ m * (h ^ (N - 1) * b) = h ^ (N - 1 - m) * b := by
        have e : h ^ (N - 1) = h ^ (N - 1 - m) * h ^ m := by rw [← pow_add]; congr 1; omega
        have hm0 : h ^ m ≠ 0 := pow_ne_zero _ D.h0
        rw [e, inv_pow]; field_simp
      rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ D.mem_adjoin _) hb
  have hφh : φ h = C h * U := by
    rw [hUdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ D.h0, map_one, one_mul]
  have e1 : φ a = C h ^ m * U ^ m * φ f := by
    rw [hadef, map_mul, map_pow, hφh, mul_pow]
  have e2 : C f + R = U ^ m * φ f := by
    have hCf : (C f : MvPowerSeries σ K) = C (h⁻¹ ^ m) * C a := by
      rw [← map_mul, hadef, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ D.h0, one_pow, one_mul]
    rw [hRdef, hCf, ← mul_add, add_sub_cancel, e1, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul,
      ← mul_pow, inv_mul_cancel₀ D.h0, one_pow, map_one, one_mul]
  refine ⟨U⁻¹ ^ m, Subalgebra.pow_mem _ (nonconstCoeffMulSubalgebra_le_mvPowerSeriesCoeffIn _ _ hUi) _, R, hR, ?_⟩
  rw [e2, ← mul_assoc, ← mul_pow, mul_comm U⁻¹ U, hUU, one_pow, one_mul]

theorem exists_pow_mul_mem_of_forall_finset (B : Subalgebra k K) {h : K} (hB : h ∈ B) (s : Finset K)
    (hs : ∀ z ∈ s, ∃ n, h ^ n * z ∈ B) :
    ∃ m, ∀ z ∈ s, h ^ m * z ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨m, hm⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
    obtain ⟨n, hn⟩ := hs j (Finset.mem_insert_self _ _)
    refine ⟨m + n, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [pow_add, mul_assoc]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hB _) hn
    · rw [pow_add, mul_comm (h ^ m), mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hB _) (hm z hz)

theorem compRescale_pow_mem_mvPowerSeriesCoeffIn_adjoin (q : SeriesAlgHom k K σ) (hq : IsDeformation q) (x : σ → K) (ε : σ → Bool) (hT : TranslatesCoords q x ε X 1)
    (s : Finset K) {θ g h h'} (D : SimpleRootPresentation (k := k) x θ g h h') (hθA : θ ∈ Algebra.adjoin k (s : Set K))
    (hxA : ∀ j, x j ∈ Algebra.adjoin k (s : Set K)) (m : ℕ)
    (hm : ∀ z ∈ s, h ^ m * z ∈ Algebra.adjoin k (insert θ (Set.range x))) (N : ℕ) (hN : m + 2 ≤ N) :
    ∀ f ∈ Algebra.adjoin k (s : Set K), compRescale q (h ^ N) f ∈ mvPowerSeriesCoeffIn (Algebra.adjoin k (s : Set K)) σ := by
  classical
  have hBA : Algebra.adjoin k (insert θ (Set.range x)) ≤ Algebra.adjoin k (s : Set K) :=
    Algebra.adjoin_le (Set.insert_subset hθA (Set.range_subset_iff.2 hxA))
  have : Algebra.adjoin k (s : Set K) ≤
      (mvPowerSeriesCoeffIn (Algebra.adjoin k (s : Set K)) σ).comap (compRescale q (h ^ N)) := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨V, hV, R, hR, hVR⟩ := exists_compRescale_eq_mul_add_of_pow_mul_mem q hq x ε hT D N (by omega) z m (by omega) (hm z hz)
    show compRescale q (h ^ N) z ∈ mvPowerSeriesCoeffIn (Algebra.adjoin k (s : Set K)) σ
    rw [hVR]
    exact Subalgebra.mul_mem _ (mvPowerSeriesCoeffIn_mono hBA hV)
      (Subalgebra.add_mem _ (C_mem_mvPowerSeriesCoeffIn (Algebra.subset_adjoin hz)) (mvPowerSeriesCoeffIn_mono hBA hR))
  exact fun f hf => this hf

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
