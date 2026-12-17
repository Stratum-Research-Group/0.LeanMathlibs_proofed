import Desingularization.LogResolution.IsometricExtensions.LinearPartMatrix
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma hasOrderAtLeast_mono {n m : ℕ} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) (hm : m ≤ n) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast m g :=
  fun J hJ => h J (lt_of_lt_of_le hJ hm)

def HasOrderAndAgrees (n k : ℕ) (x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Prop :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k x ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k y ∧ (k = 0 → x = y) ∧ (1 ≤ k → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (n + k - 1) (x - y))

lemma hasOrderAndAgrees_one (n : ℕ) : HasOrderAndAgrees n 0 (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) 1 :=
  ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, fun _ => rfl, fun h => absurd h (by omega)⟩

lemma HasOrderAndAgrees.mul {n k l : ℕ} {x y x' y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : HasOrderAndAgrees n k x y) (h' : HasOrderAndAgrees n l x' y') :
    HasOrderAndAgrees n (k + l) (x * x') (y * y') := by
  refine ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, fun hk => ?_, fun hk => ?_⟩
  · rw [h.2.2.1 (by omega), h'.2.2.1 (by omega)]
  · have e : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
    rw [e]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [h.2.2.1 rfl, sub_self, zero_mul, add_zero]
      exact hasOrderAtLeast_mono (h.2.1.mul (h'.2.2.2 (by omega))) (by omega)
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0
      rw [h'.2.2.1 rfl, sub_self, mul_zero, zero_add]
      exact hasOrderAtLeast_mono ((h.2.2.2 hk0).mul h'.2.1) (by omega)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add (hasOrderAtLeast_mono (h.1.mul (h'.2.2.2 hl0)) (by omega))
        (hasOrderAtLeast_mono ((h.2.2.2 hk0).mul h'.2.1) (by omega))

lemma HasOrderAndAgrees.pow {n k : ℕ} {x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : HasOrderAndAgrees n k x y) (e : ℕ) :
    HasOrderAndAgrees n (k * e) (x ^ e) (y ^ e) := by
  induction e with
  | zero => simpa using hasOrderAndAgrees_one (j := j) (E := E) n
  | succ e ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul h

lemma hasOrderAndAgrees_prod {n : ℕ} {ι : Type*} (s : Finset ι) (k : ι → ℕ) (x y : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (h : ∀ i ∈ s, HasOrderAndAgrees n (k i) (x i) (y i)) :
    HasOrderAndAgrees n (∑ i ∈ s, k i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAndAgrees_one (j := j) (E := E) n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma hasOrderAndAgrees_monomialSubst {n : ℕ} {u u' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hu : ∀ m, constantCoeff (u m) = 0)
    (hu' : ∀ m, constantCoeff (u' m) = 0) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (u m - u' m)) (I : Fin j →₀ ℕ) :
    HasOrderAndAgrees n I.degree (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst u I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst u' I) := by
  have h1 : ∀ m, HasOrderAndAgrees n 1 (u m) (u' m) := fun m =>
    ⟨hasOrderAtLeast_one_of_constantCoeff_eq_zero (hu m), hasOrderAtLeast_one_of_constantCoeff_eq_zero (hu' m), fun h => absurd h one_ne_zero,
      fun _ => by simpa using hd m⟩
  have := hasOrderAndAgrees_prod I.support (fun m => 1 * I m) (fun m => u m ^ I m) (fun m => u' m ^ I m)
    fun m _ => (h1 m).pow (I m)
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  rw [Finsupp.degree_apply]
  simpa using this

end

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma summable_coeff_mul_coeff_monomialSubst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (J : Fin j →₀ ℕ) : Summable fun I => coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  apply summable_of_hasFiniteSupport
  apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).subset
  intro I hI
  simp only [Function.mem_support, Set.mem_setOf_eq] at hI ⊢
  by_contra hlt
  exact hI (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I J (by omega), mul_zero])

theorem eq_of_subst_eq_of_det_ne_zero {u u' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hu : ∀ m, constantCoeff (u m) = 0)
    (hu' : ∀ m, constantCoeff (u' m) = 0) (hdet : (DerivativeDefect.linearPartMatrix w).det ≠ 0)
    (h : ∀ m, subst u (w m) = subst u' (w m)) : u = u' := by
  classical
  have key : ∀ n, ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (u m - u' m) := by
    intro n
    induction n with
    | zero => intro m J hJ; exact absurd hJ (Nat.not_lt_zero _)
    | succ n ih =>
      intro m J hJ
      by_cases hJn : J.degree < n
      · exact ih m J hJn
      have hJe : J.degree = n := by omega
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have : J = 0 := by rw [← Finsupp.degree_eq_zero_iff]; omega
        rw [this, coeff_zero_eq_constantCoeff_apply, map_sub, hu, hu', sub_zero]
      have hv : (DerivativeDefect.linearPartMatrix w).mulVec (fun b => coeff J (u b - u' b)) = 0 := by
        funext m'
        have e := congrArg (coeff J) (h m')
        rw [DerivativeDefect.coeff_subst_eq_tsum hu, DerivativeDefect.coeff_subst_eq_tsum hu'] at e
        have e2 := (summable_coeff_mul_coeff_monomialSubst hu (w m') J).tsum_sub (summable_coeff_mul_coeff_monomialSubst hu' (w m') J)
        rw [e, sub_self] at e2
        set S : Finset (Fin j →₀ ℕ) := Finset.univ.image fun b => Finsupp.single b 1 with hS
        rw [tsum_eq_sum (s := S)] at e2
        · rw [hS, Finset.sum_image (fun a _ b _ hab => Finsupp.single_left_injective one_ne_zero hab)] at e2
          simp only [Matrix.mulVec, dotProduct, DerivativeDefect.linearPartMatrix, Matrix.of_apply, Pi.zero_apply]
          rw [← e2]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [DerivativeDefect.monomialSubst_single, DerivativeDefect.monomialSubst_single, map_sub, mul_sub]
        · intro I hI
          rw [← mul_sub, ← map_sub]
          by_cases hI0 : I = 0
          · rw [hI0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, sub_self, map_zero, mul_zero]
          have hdeg : 2 ≤ I.degree := by
            by_contra hc
            rcases DerivativeDefect.eq_zero_or_eq_single_of_degree_le_one (j := j) (by omega : I.degree ≤ 1) with h' | ⟨b, hb⟩
            · exact hI0 h'
            · exact hI (by rw [hS, hb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b))
          have hg := (hasOrderAndAgrees_monomialSubst hu hu' ih I).2.2.2 (by omega)
          rw [hg J (by omega), mul_zero]
      have := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
      exact congrFun this m
  funext m
  ext J
  have := key (J.degree + 1) m J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate
