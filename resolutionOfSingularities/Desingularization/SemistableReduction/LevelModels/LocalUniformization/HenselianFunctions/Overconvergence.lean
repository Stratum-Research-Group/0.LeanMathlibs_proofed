import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselApproximation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace MultivariateHensel

theorem exists_radius_lt_mul_pow (θ b : ℝ≥0) (h : θ < b) (N : ℕ) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ t : ℝ≥0, θ₁ < t → t ≤ 1 → ∀ n ≤ N, θ < b * t ^ n := by
  have hc : ContinuousAt (fun t : ℝ≥0 => b * t ^ N) 1 := by fun_prop
  have he : ∀ᶠ t in nhds (1 : ℝ≥0), θ < b * t ^ N := hc.eventually (lt_mem_nhds (by simpa using h))
  obtain ⟨θ₁, h1, h2⟩ := exists_Ioc_subset_of_mem_nhds he ⟨0, zero_lt_one⟩
  refine ⟨θ₁, h1, fun t ht ht1 n hn => lt_of_lt_of_le (h2 ⟨ht, ht1⟩) ?_⟩
  exact mul_le_mul_right (pow_le_pow_of_le_one (by positivity) ht1 hn) b

theorem scaleVars_monomial {V σ : Type*} [CommRing V] (ν : V) (d : σ →₀ ℕ) (a : V) :
    scaleVars ν (monomial d a) = monomial d (ν ^ d.degree * a) := by
  rw [scaleVars, aeval_monomial, monomial_eq, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_eq, map_mul, map_pow]
  ring

theorem coeff_scaleVars {V σ : Type*} [CommRing V] (ν : V) (p : MvPolynomial σ V) (d : σ →₀ ℕ) :
    (scaleVars ν p).coeff d = ν ^ d.degree * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [scaleVars_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq, mul_add]

theorem exists_coeff_forall {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) (P : (σ →₀ ℕ) → R → Prop)
    (h0 : ∀ d, p.coeff d = 0 → P d 0) (h : ∀ d ∈ p.support, ∃ x, P d x) :
    ∃ p' : MvPolynomial σ R, ∀ d, P d (p'.coeff d) := by
  classical
  choose! f hf using h
  refine ⟨∑ d ∈ p.support, monomial d (f d), fun d => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hd
  · exact hf d hd
  · exact h0 d (notMem_support_iff.1 hd)

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem exists_lt_one_eq_mul_of_lt (a b : v.integer) (h : v (a : K) < v (b : K)) :
    ∃ x : v.integer, v (x : K) < 1 ∧ a = b * x := by
  have hb : v (b : K) ≠ 0 := (lt_of_le_of_lt bot_le h).ne'
  have hb' : (b : K) ≠ 0 := fun e => hb (by simp [e])
  have : v ((a : K) / b) < 1 := by
    rw [map_div₀, div_lt_one (pos_iff_ne_zero.2 hb)]; exact h
  refine ⟨⟨(a : K) / b, this.le⟩, this, Subtype.ext ?_⟩
  simp only [Subring.coe_mul]
  field_simp

def integerMaximalIdeal : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' := fun {a b} ha hb => by
    simpa using v.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    have hc : v (c : K) ≤ 1 := c.2
    have : v (c : K) * v (x : K) < 1 := lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hc) hx
    simpa using this

theorem hasSmallCoeffs_iff_mem_map_C {σ : Type*} (p : MvPolynomial σ v.integer) :
    HasSmallCoeffs v p ↔ p ∈ (integerMaximalIdeal v).map (C : v.integer →+* MvPolynomial σ v.integer) :=
  (mem_map_C_iff (I := integerMaximalIdeal v)).symm

theorem integerMaximalIdeal_le_radical_span (ϖ : v.integer) (h0 : ϖ ≠ 0) : integerMaximalIdeal v ≤ (Ideal.span {ϖ}).radical := by
  intro x hx
  have hϖ : 0 < v (ϖ : K) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact fun e => h0 (Subtype.ext e)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hϖ (show v (x : K) < 1 from hx)
  obtain ⟨z, -, hz⟩ := exists_lt_one_eq_mul_of_lt v (x ^ n) ϖ (by simpa using hn)
  exact ⟨n, Ideal.mem_span_singleton.2 ⟨z, hz⟩⟩

theorem exists_eq_C_mul_scaleVars_hasSmallCoeffs {σ : Type*} (p : MvPolynomial σ v.integer) (θ : ℝ≥0) (ϖ : v.integer)
    (hp : ∀ d, v ((p.coeff d : v.integer) : K) ≤ θ) (hθ : θ < v (ϖ : K)) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ ν : v.integer, θ₁ < v (ν : K) →
      ∃ p' : MvPolynomial σ v.integer, HasSmallCoeffs v p' ∧ p = C ϖ * scaleVars ν p' := by
  obtain ⟨θ₁, h1, h2⟩ := exists_radius_lt_mul_pow θ _ hθ p.totalDegree
  refine ⟨θ₁, h1, fun ν hν => ?_⟩
  obtain ⟨p', hp'⟩ := exists_coeff_forall p
    (fun d x => v (x : K) < 1 ∧ p.coeff d = ϖ * ν ^ d.degree * x) (fun d hd => by simp [hd])
    (fun d hd => exists_lt_one_eq_mul_of_lt v _ _ (by
      have := h2 _ hν ν.2 d.degree (le_totalDegree hd)
      simpa using lt_of_le_of_lt (hp d) this))
  refine ⟨p', fun d => (hp' d).1, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [coeff_C_mul, coeff_scaleVars, (hp' d).2, mul_assoc]

theorem exists_eq_scaleVars_hasSmallCoeffs {σ : Type*} (p : MvPolynomial σ v.integer) (hp : HasSmallCoeffs v p) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ ν : v.integer, θ₁ < v (ν : K) →
      ∃ p' : MvPolynomial σ v.integer, HasSmallCoeffs v p' ∧ p = scaleVars ν p' := by
  have := exists_eq_C_mul_scaleVars_hasSmallCoeffs v p (p.support.sup fun d => v ((p.coeff d : v.integer) : K)) 1 (fun d => by
    by_cases hd : d ∈ p.support
    · exact Finset.le_sup (f := fun d => v ((p.coeff d : v.integer) : K)) hd
    · simp [notMem_support_iff.1 hd]) (by
      simp only [OneMemClass.coe_one, map_one]
      exact (Finset.sup_lt_iff zero_lt_one).2 fun d _ => hp d)
  simpa using this

theorem exists_radius_forall_mem_finset {ι : Type*} (s : Finset ι) (P : ι → v.integer → Prop)
    (h : ∀ i ∈ s, ∃ θ : ℝ≥0, θ < 1 ∧ ∀ ν : v.integer, θ < v (ν : K) → P i ν) :
    ∃ θ : ℝ≥0, θ < 1 ∧ ∀ ν : v.integer, θ < v (ν : K) → ∀ i ∈ s, P i ν := by
  choose! θ h1 h2 using h
  exact ⟨s.sup θ, (Finset.sup_lt_iff zero_lt_one).2 h1, fun ν hν i hi =>
    h2 i hi ν (lt_of_le_of_lt (Finset.le_sup hi) hν)⟩

theorem exists_eq_map_scaleVars_hasSmallCoeffs {σ τ : Type*} (Q : MvPolynomial τ (MvPolynomial σ v.integer))
    (hQ : ∀ d, HasSmallCoeffs v (Q.coeff d)) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ ν : v.integer, θ₁ < v (ν : K) →
      ∃ Q' : MvPolynomial τ (MvPolynomial σ v.integer), (∀ d, HasSmallCoeffs v (Q'.coeff d)) ∧
        Q = MvPolynomial.map (scaleVars ν : MvPolynomial σ v.integer →ₐ[v.integer] _).toRingHom Q' := by
  obtain ⟨θ, h1, h2⟩ := exists_radius_forall_mem_finset v Q.support _ fun d _ => exists_eq_scaleVars_hasSmallCoeffs v _ (hQ d)
  refine ⟨θ, h1, fun ν hν => ?_⟩
  obtain ⟨Q', hQ'⟩ := exists_coeff_forall Q (fun d x => HasSmallCoeffs v x ∧ Q.coeff d = scaleVars ν x)
    (fun d hd => ⟨fun d => by simp, by simp [hd]⟩) (h2 ν hν)
  refine ⟨Q', fun d => (hQ' d).1, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [coeff_map, (hQ' d).2]; rfl

theorem adjugate_jacobian_mul_aeval_shift_eq {A : Type*} [CommRing A] {m : ℕ} (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → A)
    (π : A) (hy : ∀ i, π * π ∣ aeval y (G i)) (i : Fin m) :
    ∃ S : MvPolynomial (Fin m) A, ∑ j, C ((jacobian G y).adjugate i j) *
      aeval (fun l => C (y l) + C π * X l : Fin m → MvPolynomial (Fin m) A) (G j)
      = C π * (C (jacobian G y).det * X i + C π * S) := by
  have hC : ∀ p : MvPolynomial (Fin m) A,
      aeval (fun l => C (y l) : Fin m → MvPolynomial (Fin m) A) p = C (aeval y p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, hp, aeval_X]
  have h1 : ∀ j, ∃ r : MvPolynomial (Fin m) A,
      aeval (fun l => C (y l) + C π * X l : Fin m → MvPolynomial (Fin m) A) (G j)
        = C π * ∑ l, C (jacobian G y j l) * X l + C π * C π * r := by
    intro j
    have := aeval_add_sub_sub_sum_pderiv_mem_mul (Ideal.span {(C π : MvPolynomial (Fin m) A)}) (fun l => C (y l))
      (fun l => C π * X l) (fun l => Ideal.mem_span_singleton.2 ⟨_, rfl⟩) (G j)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at this
    obtain ⟨r, hr⟩ := this
    obtain ⟨g, hg⟩ := hy j
    refine ⟨r + C g, ?_⟩
    simp only [hC, hg, map_mul] at hr
    have e : ∑ l, C (aeval y (pderiv l (G j))) * (C π * X l : MvPolynomial (Fin m) A)
        = C π * ∑ l, C (jacobian G y j l) * X l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [jacobian]; ring
    rw [e] at hr
    have e2 : ((fun l => C (y l)) + fun l => C π * X l : Fin m → MvPolynomial (Fin m) A)
        = fun l => C (y l) + C π * X l := rfl
    rw [e2] at hr
    linear_combination hr
  choose r hr using h1
  refine ⟨∑ j, C ((jacobian G y).adjugate i j) * r j, ?_⟩
  have h2 : ∑ j, C ((jacobian G y).adjugate i j) * ∑ l, C (jacobian G y j l) * (X l : MvPolynomial (Fin m) A)
      = C (jacobian G y).det * X i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ j, C ((jacobian G y).adjugate i j) * (C (jacobian G y j l) * (X l : MvPolynomial (Fin m) A))
        = if i = l then C (jacobian G y).det * X l else 0 := by
      intro l
      simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    simp [this]
  rw [← h2, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hr]; ring

end MultivariateHensel
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel

theorem henselSolutionOverconvergent : HenselSolutionOverconvergent := by
  intro K _ v e m G y₀ c hc h0 hd ϖ hϖ0 hϖ1
  classical
  set M : Ideal (MvPolynomial (Fin e) v.integer) := (integerMaximalIdeal v).map C with hM
  let s : Finset (MvPolynomial (Fin e) v.integer) :=
    insert ((jacobian G y₀).det - C c) (Finset.univ.image fun i => aeval y₀ (G i))
  let I : Ideal (MvPolynomial (Fin e) v.integer) := Ideal.span s
  have hIM : I ≤ M := by
    refine Ideal.span_le.2 fun x hx => ?_
    simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hx
    rcases hx with rfl | ⟨i, -, rfl⟩
    · exact (hasSmallCoeffs_iff_mem_map_C v _).1 hd
    · exact (hasSmallCoeffs_iff_mem_map_C v _).1 (h0 i)
  have hrad : M ≤ (Ideal.span {(C ϖ * C ϖ : MvPolynomial (Fin e) v.integer)}).radical := by
    refine (Ideal.map_mono (integerMaximalIdeal_le_radical_span v (ϖ * ϖ) (mul_ne_zero hϖ0 hϖ0))).trans
      ((Ideal.map_radical_le _).trans ?_)
    rw [Ideal.map_span, Set.image_singleton, map_mul]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hIM.trans hrad) ⟨s, rfl⟩
  have hdI : (jacobian G y₀).det - C c ∈ I := Ideal.subset_span (by simp [s])
  obtain ⟨y, hy⟩ := exists_seq_aeval_mem_pow_succ I G (C c) (hc.map C) y₀ hdI
    (fun i => Ideal.subset_span (by
      simp only [s, Finset.coe_insert, Finset.coe_image]
      exact Or.inr ⟨i, by simp, rfl⟩))
  have hd1 : (jacobian G (y n)).det - C c ∈ M := by
    have := add_mem (det_jacobian_sub_det_mem I G y₀ (y n) (hy n).2.1) hdI
    exact hIM (by simpa using this)
  choose S hS using adjugate_jacobian_mul_aeval_shift_eq G (y n) (C ϖ) fun i =>
    Ideal.mem_span_singleton.1 (hn (Ideal.pow_le_pow_right (Nat.le_succ n) ((hy n).1 i)))
  let Q : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) v.integer) := fun i =>
    C ((jacobian G (y n)).det - C c) * X i + C (C ϖ) * S i
  have hQ : ∀ i d, HasSmallCoeffs v ((Q i).coeff d) := by
    intro i
    have : Q i ∈ M.map (C : _ →+* MvPolynomial (Fin m) _) :=
      add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hd1))
        (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hϖ1)))
    exact fun d => (hasSmallCoeffs_iff_mem_map_C v _).2 (mem_map_C_iff.1 this d)
  obtain ⟨θ, h1, h2⟩ := exists_radius_forall_mem_finset v Finset.univ _ fun i _ => exists_eq_map_scaleVars_hasSmallCoeffs v (Q i) (hQ i)
  refine ⟨y n, θ, h1, fun i => (hasSmallCoeffs_iff_mem_map_C v _).2 (hIM ((hy n).2.1 i)), (hasSmallCoeffs_iff_mem_map_C v _).2 hd1,
    fun ν hν => ?_⟩
  choose Q' hQ1 hQ2 using fun i => h2 ν hν i (Finset.mem_univ i)
  refine ⟨fun i => C (C c) * X i + Q' i, fun i d => by simpa using hQ1 i d, fun i => ?_⟩
  rw [hS i, map_add, ← hQ2 i, map_mul, map_C, map_X]
  have : (scaleVars ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (C c) = C c := by
    simp [scaleVars]
  rw [this]
  simp only [Q, map_sub]
  ring

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
