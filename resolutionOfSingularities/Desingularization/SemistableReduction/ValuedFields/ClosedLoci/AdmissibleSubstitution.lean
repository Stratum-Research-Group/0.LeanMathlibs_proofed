import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstLinearPart
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma support_mono {n m : ℕ} {g : series j E} (h : support n g) (hm : m ≤ n) : support m g :=
  fun J hJ => h J (lt_of_lt_of_le hJ hm)

def IsAdmissible (n k : ℕ) (x y : series j E) : Prop :=
  support k x ∧ support k y ∧ (k = 0 → x = y) ∧ (1 ≤ k → support (n + k - 1) (x - y))

lemma good_one (n : ℕ) : IsAdmissible n 0 (1 : series j E) 1 :=
  ⟨support_one, support_one, fun _ => rfl, fun h => absurd h (by omega)⟩

lemma IsAdmissible.mul {n k l : ℕ} {x y x' y' : series j E} (h : IsAdmissible n k x y) (h' : IsAdmissible n l x' y') :
    IsAdmissible n (k + l) (x * x') (y * y') := by
  refine ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, fun hk => ?_, fun hk => ?_⟩
  · rw [h.2.2.1 (by omega), h'.2.2.1 (by omega)]
  · have e : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
    rw [e]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [h.2.2.1 rfl, sub_self, zero_mul, add_zero]
      exact support_mono (h.2.1.mul (h'.2.2.2 (by omega))) (by omega)
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0
      rw [h'.2.2.1 rfl, sub_self, mul_zero, zero_add]
      exact support_mono ((h.2.2.2 hk0).mul h'.2.1) (by omega)
    · exact support.add (support_mono (h.1.mul (h'.2.2.2 hl0)) (by omega))
        (support_mono ((h.2.2.2 hk0).mul h'.2.1) (by omega))

lemma IsAdmissible.pow {n k : ℕ} {x y : series j E} (h : IsAdmissible n k x y) (e : ℕ) :
    IsAdmissible n (k * e) (x ^ e) (y ^ e) := by
  induction e with
  | zero => simpa using good_one (j := j) (E := E) n
  | succ e ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul h

lemma good_prod {n : ℕ} {ι : Type*} (s : Finset ι) (k : ι → ℕ) (x y : ι → series j E)
    (h : ∀ i ∈ s, IsAdmissible n (k i) (x i) (y i)) :
    IsAdmissible n (∑ i ∈ s, k i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_one (j := j) (E := E) n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma card_support_le_one_of_const {g : series j E} (h : constantCoeff g = 0) : support 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma good_monomial {n : ℕ} {u u' : Fin j → series j E} (hu : ∀ m, constantCoeff (u m) = 0)
    (hu' : ∀ m, constantCoeff (u' m) = 0) (hd : ∀ m, support n (u m - u' m)) (I : Fin j →₀ ℕ) :
    IsAdmissible n I.degree (monomialSet u I) (monomialSet u' I) := by
  have h1 : ∀ m, IsAdmissible n 1 (u m) (u' m) := fun m =>
    ⟨card_support_le_one_of_const (hu m), card_support_le_one_of_const (hu' m), fun h => absurd h one_ne_zero,
      fun _ => by simpa using hd m⟩
  have := good_prod I.support (fun m => 1 * I m) (fun m => u m ^ I m) (fun m => u' m ^ I m)
    fun m _ => (h1 m).pow (I m)
  unfold monomialSet Finsupp.prod
  rw [Finsupp.degree_apply]
  simpa using this

end

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma summable_subst_terms {τ : Fin j → series j E} (h0 : ∀ m, constantCoeff (τ m) = 0) (f : series j E)
    (J : Fin j →₀ ℕ) : Summable fun I => coeff I f * coeff J (monomialSet τ I) := by
  classical
  let s := (finite_setOf_degree_le (σ := Fin j) J.degree).toFinset
  refine summable_of_ne_finset_zero (s := s) fun I hI => ?_
  have hlt : ¬ I.degree ≤ J.degree := fun h =>
    hI (((finite_setOf_degree_le (σ := Fin j) J.degree).mem_toFinset).2 h)
  by_contra hI
  exact hI (by rw [support_monomial h0 I J (by omega), mul_zero])

theorem rigid {u u' w : Fin j → series j E} (hu : ∀ m, constantCoeff (u m) = 0)
    (hu' : ∀ m, constantCoeff (u' m) = 0) (hdet : (TowerDefect.linearMap w).det ≠ 0)
    (h : ∀ m, subst u (w m) = subst u' (w m)) : u = u' := by
  classical
  have key : ∀ n, ∀ m, support n (u m - u' m) := by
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
      have hv : (TowerDefect.linearMap w).mulVec (fun b => coeff J (u b - u' b)) = 0 := by
        funext m'
        have e := congrArg (coeff J) (h m')
        rw [TowerDefect.coeff_subst_eq_tsum hu, TowerDefect.coeff_subst_eq_tsum hu'] at e
        have e2 := (summable_subst_terms hu (w m') J).tsum_sub (summable_subst_terms hu' (w m') J)
        rw [e, sub_self] at e2
        set S : Finset (Fin j →₀ ℕ) := Finset.univ.image fun b => Finsupp.single b 1 with hS
        rw [tsum_eq_sum (s := S)] at e2
        · rw [hS, Finset.sum_image (fun a _ b _ hab => Finsupp.single_left_injective one_ne_zero hab)] at e2
          simp only [Matrix.mulVec, dotProduct, TowerDefect.linearMap, Matrix.of_apply, Pi.zero_apply]
          rw [← e2]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [TowerDefect.monomial_subst_single, TowerDefect.monomial_subst_single, map_sub, mul_sub]
        · intro I hI
          rw [← mul_sub, ← map_sub]
          by_cases hI0 : I = 0
          · rw [hI0, monomialSum_zero, monomialSum_zero, sub_self, map_zero, mul_zero]
          have hdeg : 2 ≤ I.degree := by
            by_contra hc
            rcases TowerDefect.degree_le_one (j := j) (by omega : I.degree ≤ 1) with h' | ⟨b, hb⟩
            · exact hI0 h'
            · exact hI (by rw [hS, hb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b))
          have hg := (good_monomial hu hu' ih I).2.2.2 (by omega)
          rw [hg J (by omega), mul_zero]
      have := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
      exact congrFun this m
  funext m
  ext J
  have := key (J.degree + 1) m J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance
