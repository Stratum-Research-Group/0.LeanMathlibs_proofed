import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.AdicCompletionRepresentative
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
import Desingularization.LogResolution.ThickLocalUniformization.UniqueSolutions
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.OverconvergenceRescaling
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem valuation_coeff_mul_le {σ : Type*} (p q : MvPolynomial σ v.integer) (a b : ℝ≥0)
    (hp : ∀ d, v ((p.coeff d : v.integer) : K) ≤ a) (hq : ∀ d, v ((q.coeff d : v.integer) : K) ≤ b) :
    ∀ d, v (((p * q).coeff d : v.integer) : K) ≤ a * b := by
  classical
  intro d
  rw [coeff_mul]
  push_cast
  refine v.map_sum_le fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hp _) (hq _)

theorem valuation_coeff_prod_le_pow {σ : Type*} {ι : Type*} (a : ι → MvPolynomial σ v.integer) (l : ℝ≥0)
    (ha : ∀ i d, v (((a i).coeff d : v.integer) : K) ≤ l) :
    ∀ (M : ℕ) (w : Fin M → ι) d, v (((∏ k, a (w k)).coeff d : v.integer) : K) ≤ l ^ M := by
  intro M
  induction M with
  | zero =>
    intro w d
    classical
    rw [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ M ih =>
    intro w d
    rw [Fin.prod_univ_succ, pow_succ, mul_comm (l ^ M) l]
    exact valuation_coeff_mul_le v _ _ _ _ (ha _) (ih _) d

theorem exists_eq_C_mul_of_valuation_coeff_le {σ : Type*} (p : MvPolynomial σ v.integer) (μ : v.integer) (hμ : μ ≠ 0)
    (h : ∀ d, v ((p.coeff d : v.integer) : K) ≤ v (μ : K)) : ∃ q, p = C μ * q := by
  have hμK : (μ : K) ≠ 0 := fun e => hμ (Subtype.ext e)
  have hv : v (μ : K) ≠ 0 := by simpa using hμK
  obtain ⟨q, hq⟩ := exists_mvPolynomial_forall_coeff p (fun d x => p.coeff d = μ * x) (fun d hd => by simp [hd]) fun d _ => by
    have : v (((p.coeff d : v.integer) : K) / μ) ≤ 1 := by
      rw [map_div₀, div_le_one (pos_iff_ne_zero.2 hv)]; exact h d
    refine ⟨⟨((p.coeff d : v.integer) : K) / μ, this⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul]
    field_simp
  exact ⟨q, MvPolynomial.ext _ _ fun d => by rw [coeff_C_mul]; exact hq d⟩

theorem exists_prod_eq_C_mul_of_coeff_lt_one {σ : Type*} {ι : Type*} [Fintype ι] (a : ι → MvPolynomial σ v.integer)
    (ha : ∀ i d, v (((a i).coeff d : v.integer) : K) < 1) (μ : v.integer) (hμ : μ ≠ 0) :
    ∃ M : ℕ, ∀ w : Fin M → ι, ∃ q, ∏ k, a (w k) = C μ * q := by
  classical
  let l : ℝ≥0 := Finset.univ.sup fun i => (a i).support.sup fun d => v (((a i).coeff d : v.integer) : K)
  have hl : ∀ i d, v (((a i).coeff d : v.integer) : K) ≤ l := fun i d => by
    by_cases hd : d ∈ (a i).support
    · exact le_trans (Finset.le_sup (f := fun d => v (((a i).coeff d : v.integer) : K)) hd)
        (Finset.le_sup (f := fun i => (a i).support.sup fun d => v (((a i).coeff d : v.integer) : K))
          (Finset.mem_univ i))
    · rw [notMem_support_iff.1 hd]; simp
  have hl1 : l < 1 := by
    refine (Finset.sup_lt_iff zero_lt_one).2 fun i _ => (Finset.sup_lt_iff zero_lt_one).2 fun d _ => ha i d
  have hμK : (μ : K) ≠ 0 := fun e => hμ (Subtype.ext e)
  have hv : 0 < v (μ : K) := pos_iff_ne_zero.2 (by simpa using hμK)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hv hl1
  refine ⟨M, fun w => exists_eq_C_mul_of_valuation_coeff_le v _ μ hμ fun d => ?_⟩
  exact (valuation_coeff_prod_le_pow v a l hl M w d).trans hM.le

theorem mem_spanSmallConstants_iff (R : Subring K) (hR : R ≤ v.integer) {e : ℕ} (p : MvPolynomial (Fin e) R) :
    p ∈ spanSmallConstants v R e ↔ ∀ d, v ((p.coeff d : R) : K) < 1 := by
  refine ⟨fun h => ?_, mem_spanSmallConstants v R p⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    intro d
    rw [coeff_C]
    split_ifs
    · exact hr
    · simp
  | zero => intro d; simp
  | add x y _ _ hx hy =>
    intro d
    rw [MvPolynomial.coeff_add_apply, Subring.coe_add]
    exact (v.map_add _ _).trans_lt (max_lt (hx d) (hy d))
  | smul a x _ hx =>
    intro d
    classical
    rw [smul_eq_mul, coeff_mul]
    push_cast
    refine v.map_sum_lt one_ne_zero fun y _ => ?_
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (hR (a.coeff y.1).2) bot_le (hx y.2)

section
variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A}

noncomputable def exponentBox (n M : ℕ) : Finset (Fin n →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => M)

theorem mem_exponentBox {n M : ℕ} {d : Fin n →₀ ℕ} : d ∈ exponentBox n M ↔ ∀ i, d i ≤ M := by
  rw [exponentBox, Finset.mem_Iic, Finsupp.le_def]
  simp

noncomputable def truncatedSeries (P : HenselianFunctions.ImplicitPresentation κ I) (M : ℕ) (l : Fin P.r) : MvPolynomial (Fin (P.n l)) κ :=
  ∑ d ∈ exponentBox (P.n l) M, monomial d (P.φ l d)

theorem coeff_truncatedSeries_of_le (P : HenselianFunctions.ImplicitPresentation κ I) (M : ℕ) (l : Fin P.r) (d : Fin (P.n l) →₀ ℕ) (hd : ∀ i, d i ≤ M) :
    (truncatedSeries P M l).coeff d = P.φ l d := by
  classical
  rw [truncatedSeries, coeff_sum]
  refine (Finset.sum_eq_single_of_mem d (mem_exponentBox.2 hd) fun b _ hb => ?_).trans ?_
  · rw [coeff_monomial, if_neg hb]
  · rw [coeff_monomial, if_pos rfl]

noncomputable def truncationSubst (P : HenselianFunctions.ImplicitPresentation κ I) (M : ℕ) : Fin P.m ⊕ Fin P.r → MvPolynomial (Fin P.m) A :=
  Sum.elim X fun l => bind₁ (fun i => X (P.arg l i)) (MvPolynomial.map (algebraMap κ A) (truncatedSeries P M l))

noncomputable def truncatedSystem (P : HenselianFunctions.ImplicitPresentation κ I) (M : ℕ) (j : Fin P.m) : MvPolynomial (Fin P.m) A :=
  bind₁ (truncationSubst P M) (P.G j)

theorem pderiv_bind₁ {σ τ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] (S : σ → MvPolynomial τ R)
    (x : τ) (p : MvPolynomial σ R) :
    pderiv x (bind₁ S p) = ∑ v, bind₁ S (pderiv v p) * pderiv x (S v) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p w hp =>
    have e1 : ∀ v, bind₁ S (pderiv v (p * X w)) * pderiv x (S v) =
        S w * (bind₁ S (pderiv v p) * pderiv x (S v)) + (if v = w then bind₁ S p * pderiv x (S v) else 0) := by
      intro v
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, bind₁_X_right]
      by_cases h : v = w
      · subst h; rw [pderiv_X_self, map_one, if_pos rfl]; ring
      · have : pderiv v (X w : MvPolynomial σ R) = 0 := by simp [pderiv_X, Ne.symm h]
        rw [this, map_zero, if_neg h]; ring
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq' Finset.univ w, if_pos (Finset.mem_univ w), map_mul, bind₁_X_right, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring

theorem constantCoeff_pderiv {σ R : Type*} [CommRing R] (i : σ) (p : MvPolynomial σ R) :
    constantCoeff (pderiv i p) = p.coeff (Finsupp.single i 1) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, constantCoeff_monomial, coeff_monomial]
    by_cases hs : s = Finsupp.single i 1
    · subst hs; simp
    · rw [if_neg hs]
      split_ifs with h
      · have : s i = 0 := by
          by_contra hne
          apply hs
          ext k
          have hk := congrArg (fun f => f k) h
          simp only [Finsupp.tsub_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply] at hk
          by_cases hki : i = k
          · subst hki; simp only [if_true] at hk; simp; omega
          · simp only [if_neg hki] at hk; simp [hki]; omega
        simp [this]
      · rfl
  | add p q hp hq => simp [hp, hq]

theorem mk_aeval_map_eq_constantCoeff {n : ℕ} (p : MvPolynomial (Fin n) κ) (z : Fin n → A) (hz : ∀ i, z i ∈ I) :
    Ideal.Quotient.mk I (aeval z (MvPolynomial.map (algebraMap κ A) p))
      = Ideal.Quotient.mk I (algebraMap κ A (constantCoeff p)) := by
  rw [aeval_map_algebraMap, aeval_def, eval₂_comp_left]
  have : (⇑(Ideal.Quotient.mk I) ∘ z) = 0 := funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hz i)
  rw [this, eval₂_eq_eval_map, eval_zero, constantCoeff_map]
  rfl

theorem mk_aeval_bind₁_truncationSubst_of_argument_mem (P : HenselianFunctions.ImplicitPresentation κ I) (J : Ideal A) (hJ : ∀ l i, P.y₀ (P.arg l i) ∈ J) (M : ℕ)
    (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    Ideal.Quotient.mk J (aeval P.y₀ (bind₁ (truncationSubst P M) p))
      = Ideal.Quotient.mk J (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) p) := by
  rw [aeval_bind₁, aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext k
  rcases k with b | l
  · simp [truncationSubst]
  · simp only [Function.comp_apply, truncationSubst, Sum.elim_inr]
    rw [aeval_bind₁]
    simp only [aeval_X]
    rw [mk_aeval_map_eq_constantCoeff _ _ fun i => hJ l i]
    rw [constantCoeff_eq]
    exact congrArg _ (congrArg _ (coeff_truncatedSeries_of_le P M l 0 fun i => by simp))

end

section
variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A}

theorem mk_aeval_pderiv_truncationSubst_inr (P : HenselianFunctions.ImplicitPresentation κ I) (J : Ideal A) (hJ : ∀ l i, P.y₀ (P.arg l i) ∈ J) (M : ℕ) (hM : 1 ≤ M)
    (l : Fin P.r) (a : Fin P.m) :
    Ideal.Quotient.mk J (aeval P.y₀ (pderiv a (truncationSubst P M (Sum.inr l))))
      = Ideal.Quotient.mk J (∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1))
          else 0) := by
  classical
  simp only [truncationSubst, Sum.elim_inr]
  rw [pderiv_bind₁, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, aeval_bind₁, pderiv_map]
  simp only [aeval_X]
  rw [mk_aeval_map_eq_constantCoeff _ _ fun k => hJ l k, constantCoeff_pderiv,
    coeff_truncatedSeries_of_le P M l _ fun k => by rw [Finsupp.single_apply]; split_ifs <;> omega, pderiv_X]
  by_cases h : P.arg l i = a
  · subst h; simp
  · simp [h]

theorem mk_aeval_pderiv_truncatedSystem (P : HenselianFunctions.ImplicitPresentation κ I) (J : Ideal A) (hJ : ∀ l i, P.y₀ (P.arg l i) ∈ J) (M : ℕ) (hM : 1 ≤ M)
    (j a : Fin P.m) :
    Ideal.Quotient.mk J (aeval P.y₀ (pderiv a (truncatedSystem P M j)))
      = Ideal.Quotient.mk J (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0) := by
  classical
  rw [truncatedSystem, pderiv_bind₁, map_sum, map_sum, Fintype.sum_sum_type, map_add, map_sum]
  simp only [map_mul, mk_aeval_bind₁_truncationSubst_of_argument_mem P J hJ]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp [truncationSubst]
    · intro b _ hb
      simp [truncationSubst, pderiv_X, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [mk_aeval_pderiv_truncationSubst_inr P J hJ M hM l a]

noncomputable def argumentIdeal (P : HenselianFunctions.ImplicitPresentation κ I) : Ideal A :=
  Ideal.span (Set.range fun li : (Σ l : Fin P.r, Fin (P.n l)) => P.y₀ (P.arg li.1 li.2))

theorem initialValue_seriesArgument_mem_argumentIdeal (P : HenselianFunctions.ImplicitPresentation κ I) (l : Fin P.r) (i : Fin (P.n l)) : P.y₀ (P.arg l i) ∈ argumentIdeal P :=
  Ideal.subset_span ⟨⟨l, i⟩, rfl⟩

theorem truncatedSystem_sub_mem_argumentIdeal (P : HenselianFunctions.ImplicitPresentation κ I) (M : ℕ) (hM : 1 ≤ M) :
    (∀ j, aeval P.y₀ (truncatedSystem P M j) - aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (P.G j)
      ∈ argumentIdeal P) ∧
    (Matrix.of fun (j a : Fin P.m) => aeval P.y₀ (pderiv a (truncatedSystem P M j))).det -
      (Matrix.of fun (j a : Fin P.m) =>
        aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0).det
      ∈ argumentIdeal P := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq]
    exact mk_aeval_bind₁_truncationSubst_of_argument_mem P _ (initialValue_seriesArgument_mem_argumentIdeal P) M (P.G j)
  · rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
    congr 1
    ext j a
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact mk_aeval_pderiv_truncatedSystem P _ (initialValue_seriesArgument_mem_argumentIdeal P) M hM j a

end

section
variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem box_eq_exponentBox (n M : ℕ) : Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.box n M = exponentBox n M := by
  ext d; rw [Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.mem_box_iff, mem_exponentBox]

theorem seriesValue_eq_truncatedSeries_add_tail (P : HenselianFunctions.ImplicitPresentation κ I) (π : A →+* F) (hπ : ∀ c : κ, ‖π (algebraMap κ A c)‖ ≤ 1)
    (y : Fin P.m → F) (l : Fin P.r) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hy : ∀ i, ‖y (P.arg l i)‖ ≤ θ) (M : ℕ) :
    P.seriesValue π y l = eval₂ π (fun i => y (P.arg l i)) (MvPolynomial.map (algebraMap κ A) (truncatedSeries P M l)) +
      ∑ i, y (P.arg l i) ^ (M + 1) *
        ∑' e, π (algebraMap κ A (Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.tailSeries M (P.φ l : (Fin (P.n l) →₀ ℕ) → κ) i e)) *
          ∏ j, y (P.arg l j) ^ e j := by
  classical
  unfold HenselianFunctions.ImplicitPresentation.seriesValue
  rw [Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.tsum_eq_sum_box_add_tailSeries h0 h1 (fun d => π (algebraMap κ A (P.φ l d))) (fun d => hπ _)
    (fun i => y (P.arg l i)) hy M]
  congr 1
  · rw [truncatedSeries, map_sum, eval₂_sum, box_eq_exponentBox]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_monomial, eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine tsum_congr fun e => ?_
    congr 1
    unfold Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.tailSeries
    split_ifs <;> simp

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

def integerMaximalIdeal : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (v.map_add _ _).trans_lt (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 bot_le hx

theorem exists_isUnit_valuation_coeff_sub_C_lt_one {e : ℕ} (D u : MvPolynomial (Fin e) v.integer)
    (h : ∀ d, v (((u * D - 1).coeff d : v.integer) : K) < 1) :
    ∃ c : v.integer, IsUnit c ∧ ∀ d, v (((D - C c).coeff d : v.integer) : K) < 1 := by
  have hp : (integerMaximalIdeal v).IsPrime := by
    refine ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
    · have : (1 : v.integer) ∈ integerMaximalIdeal v := ht ▸ Submodule.mem_top
      have : v ((1 : v.integer) : K) < 1 := this
      simp at this
    · by_contra hn
      push Not at hn
      have hx : v (x : K) = 1 := le_antisymm x.2 (not_lt.1 hn.1)
      have hy : v (y : K) = 1 := le_antisymm y.2 (not_lt.1 hn.2)
      have : v ((x * y : v.integer) : K) < 1 := hxy
      simp [hx, hy] at this
  have hz : ∀ q : MvPolynomial (Fin e) v.integer,
      (∀ d, v ((q.coeff d : v.integer) : K) < 1) ↔ MvPolynomial.map (Ideal.Quotient.mk (integerMaximalIdeal v)) q = 0 := fun q => by
    rw [MvPolynomial.ext_iff]
    exact forall_congr' fun d => by
      rw [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem]; rfl
  have hu : IsUnit (MvPolynomial.map (Ideal.Quotient.mk (integerMaximalIdeal v)) D) := by
    rw [hz, map_sub, map_mul, map_one, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  obtain ⟨c, hc, hD⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨c, ?_, (hz _).2 (by rw [map_sub, hD, map_C, sub_self])⟩
  rw [(Valuation.integer.integers v).isUnit_iff_valuation_eq_one]
  by_contra hne
  have hx : c ∈ integerMaximalIdeal v := lt_of_le_of_ne c.2 hne
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx] at hc
  exact not_isUnit_zero hc

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_map_scaleVariables_eq_of_coeff_le {τ σ : Type*} (Q : MvPolynomial τ (MvPolynomial σ v.integer)) (θ₀ : ℝ≥0) (hθ : θ₀ < 1)
    (hQ : ∀ d d', v ((((Q.coeff d).coeff d') : v.integer) : K) ≤ θ₀) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ ν : v.integer, θ₁ < v (ν : K) →
      ∃ Q' : MvPolynomial τ (MvPolynomial σ v.integer),
        (∀ d d', v ((((Q'.coeff d).coeff d') : v.integer) : K) < 1) ∧
        Q = MvPolynomial.map (scaleVariables ν : MvPolynomial σ v.integer →ₐ[v.integer] _).toRingHom Q' := by
  classical
  have h1 : θ₀ < v ((1 : v.integer) : K) := by simpa using hθ
  choose θd hθd hpr using fun d => exists_radius_eq_C_mul_scaleVariables v (Q.coeff d) θ₀ 1 (hQ d) h1
  refine ⟨Q.support.sup θd, (Finset.sup_lt_iff zero_lt_one).2 fun d _ => hθd d, fun ν hν => ?_⟩
  obtain ⟨Q', hQ'⟩ := exists_mvPolynomial_forall_coeff Q
    (fun d x => (∀ d', v (((x.coeff d') : v.integer) : K) < 1) ∧ Q.coeff d = scaleVariables ν x)
    (fun d hd => ⟨fun d' => by simp, by rw [hd, map_zero]⟩)
    (fun d hd => by
      obtain ⟨p', hp'1, hp'2⟩ := hpr d ν (lt_of_le_of_lt (Finset.le_sup hd) hν)
      exact ⟨p', hp'1, by rw [hp'2, map_one, one_mul]⟩)
  refine ⟨Q', fun d => (hQ' d).1, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [coeff_map]
  exact (hQ' d).2

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem valuation_coeff_le_of_mem_span {σ : Type*} (S : Set (MvPolynomial σ v.integer)) (l : ℝ≥0)
    (hS : ∀ p ∈ S, ∀ d, v ((p.coeff d : v.integer) : K) ≤ l) (p : MvPolynomial σ v.integer)
    (hp : p ∈ Ideal.span S) : ∀ d, v ((p.coeff d : v.integer) : K) ≤ l := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; simp
  | add x y _ _ hx hy =>
    intro d
    rw [MvPolynomial.coeff_add_apply, Subring.coe_add]
    exact (v.map_add _ _).trans (max_le (hx d) (hy d))
  | smul a x _ hx =>
    intro d
    rw [smul_eq_mul]
    have := valuation_coeff_mul_le v a x 1 l (fun d => (a.coeff d).2) hx d
    rwa [one_mul] at this

theorem truncatedSystem_valuation_coeff_le {κ' : Type u} [Field κ'] {e : ℕ} [Algebra κ' (MvPolynomial (Fin e) v.integer)]
    (P : HenselianFunctions.ImplicitPresentation κ' (spanSmallConstants v v.integer e)) (l : ℝ≥0) (c : v.integer)
    (harg : ∀ a i d, v ((((P.y₀ (P.arg a i)).coeff d) : v.integer) : K) ≤ l)
    (hres : ∀ j d, v ((((aeval (Sum.elim P.y₀ fun a => algebraMap κ' _ (P.φ a 0)) (P.G j)
      : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l)
    (hdet : ∀ d, v (((((Matrix.of fun (j a : Fin P.m) =>
        aeval (Sum.elim P.y₀ fun l => algebraMap κ' _ (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ' _ (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ' _ (P.φ l (Finsupp.single i 1)) else 0).det
        - C c).coeff d) : v.integer) : K) ≤ l)
    (M : ℕ) (hM : 1 ≤ M) :
    (∀ j d, v ((((aeval P.y₀ (truncatedSystem P M j) : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l) ∧
    ∀ d, v ((((Matrix.of fun (j a : Fin P.m) => aeval P.y₀ (pderiv a (truncatedSystem P M j))).det - C c).coeff d
        : v.integer) : K) ≤ l := by
  have hJ : ∀ p ∈ argumentIdeal P, ∀ d, v ((p.coeff d : v.integer) : K) ≤ l :=
    valuation_coeff_le_of_mem_span v _ l (by rintro _ ⟨⟨a, i⟩, rfl⟩; exact harg a i)
  obtain ⟨h1, h2⟩ := truncatedSystem_sub_mem_argumentIdeal P M hM
  refine ⟨fun j d => ?_, fun d => ?_⟩
  · have e1 : aeval P.y₀ (truncatedSystem P M j) = (aeval P.y₀ (truncatedSystem P M j) -
        aeval (Sum.elim P.y₀ fun l => algebraMap κ' _ (P.φ l 0)) (P.G j)) +
        aeval (Sum.elim P.y₀ fun l => algebraMap κ' _ (P.φ l 0)) (P.G j) := by ring
    rw [e1, MvPolynomial.coeff_add_apply, Subring.coe_add]
    exact (v.map_add _ _).trans (max_le (hJ _ (h1 j) d) (hres j d))
  · rw [← sub_add_sub_cancel _ (Matrix.of fun (j a : Fin P.m) =>
        aeval (Sum.elim P.y₀ fun l => algebraMap κ' _ (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ' _ (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ' _ (P.φ l (Finsupp.single i 1)) else 0).det,
      MvPolynomial.coeff_add_apply, Subring.coe_add]
    exact (v.map_add _ _).trans (max_le (hJ _ h2 d) (hdet d))

end

section
variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}

noncomputable def jacobian (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → C) : Matrix (Fin m) (Fin m) C :=
  fun i j => aeval y (pderiv j (G i))

theorem exists_aeval_add_eq_add_sum_pderiv (J : Ideal C) (y δ : Fin m → C) (hδ : ∀ i, δ i ∈ J) (G : MvPolynomial (Fin m) A) :
    ∃ n : Fin m → C, (∀ j, n j ∈ J) ∧
      aeval (y + δ) G = aeval y G + ∑ j, (aeval y (pderiv j G) + n j) * δ j := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => J.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨n, hn, e⟩ := hp
    obtain ⟨n', hn', e'⟩ := hq
    refine ⟨n + n', fun j => J.add_mem (hn j) (hn' j), ?_⟩
    rw [map_add, map_add, e, e', add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, Pi.add_apply]; ring
  | mul_X p k hp =>
    obtain ⟨n, hn, e⟩ := hp
    refine ⟨fun j => n j * y k + (aeval y (pderiv j p) + n j) * δ k,
      fun j => J.add_mem (J.mul_mem_right _ (hn j)) (J.mul_mem_left _ (hδ k)), ?_⟩
    have h1 : ∀ j, (aeval y (pderiv j (p * X k)) + (n j * y k + (aeval y (pderiv j p) + n j) * δ k)) * δ j
        = (aeval y (pderiv j p) + n j) * δ j * (y k + δ k) + (if k = j then aeval y p * δ j else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X]
      by_cases h : k = j
      · subst h; simp; ring
      · simp [h]; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    rw [map_mul, map_mul, e, aeval_X, aeval_X, Pi.add_apply]; ring

theorem aeval_add_sub_sub_sum_pderiv_mem_mul (J : Ideal C) (y δ : Fin m → C) (hδ : ∀ i, δ i ∈ J) (G : MvPolynomial (Fin m) A) :
    aeval (y + δ) G - aeval y G - ∑ j, aeval y (pderiv j G) * δ j ∈ J * J := by
  obtain ⟨n, hn, e⟩ := exists_aeval_add_eq_add_sum_pderiv J y δ hδ G
  have : aeval (y + δ) G - aeval y G - ∑ j, aeval y (pderiv j G) * δ j = ∑ j, n j * δ j := by
    rw [e]; simp only [add_mul, Finset.sum_add_distrib]; ring
  rw [this]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hn j) (hδ j)

theorem aeval_sub_aeval_mem_of_sub_mem (J : Ideal C) (y y' : Fin m → C) (h : ∀ i, y' i - y i ∈ J)
    (G : MvPolynomial (Fin m) A) : aeval y' G - aeval y G ∈ J := by
  obtain ⟨n, -, e⟩ := exists_aeval_add_eq_add_sum_pderiv J y (y' - y) h G
  rw [add_sub_cancel] at e
  rw [e, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun j _ => J.mul_mem_left _ (h j)

theorem det_jacobian_sub_mem_of_sub_mem (J : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (y y' : Fin m → C)
    (h : ∀ i, y' i - y i ∈ J) : (jacobian G y').det - (jacobian G y).det ∈ J := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.2 (aeval_sub_aeval_mem_of_sub_mem J y y' h _)

theorem exists_newton_step (I : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (c : C) (hc : IsUnit c)
    (y : Fin m → C) (hd : (jacobian G y).det - c ∈ I) (n : ℕ) (hy : ∀ i, aeval y (G i) ∈ I ^ (n + 1)) :
    ∃ y' : Fin m → C, (∀ i, aeval y' (G i) ∈ I ^ (n + 2)) ∧ ∀ i, y' i - y i ∈ I ^ (n + 1) := by
  obtain ⟨u, hu⟩ := hc.exists_left_inv
  set g : Fin m → C := fun i => aeval y (G i) with hg
  set δ : Fin m → C := (-u) • (jacobian G y).adjugate.mulVec g with hδ
  have hδI : ∀ i, δ i ∈ I ^ (n + 1) := fun i => by
    simp only [hδ, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j))
  have hJ : (jacobian G y).mulVec δ = (-u * (jacobian G y).det) • g := by
    rw [hδ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]
  refine ⟨y + δ, fun i => ?_, fun i => by simpa using hδI i⟩
  have h1 := aeval_add_sub_sub_sum_pderiv_mem_mul _ y δ hδI (G i)
  have h2 : ∑ j, aeval y (pderiv j (G i)) * δ j = (-u * (jacobian G y).det) * g i := by
    have := congrFun hJ i
    simpa [Matrix.mulVec, dotProduct, jacobian] using this
  rw [h2] at h1
  have h3 : I ^ (n + 1) * I ^ (n + 1) ≤ I ^ (n + 2) := by
    rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  have h4 : g i * (-u * ((jacobian G y).det - c)) ∈ I ^ (n + 2) := by
    rw [pow_succ]; exact Ideal.mul_mem_mul (hy i) (I.mul_mem_left _ hd)
  have := add_mem (h3 h1) h4
  convert this using 1
  simp only [hg]
  linear_combination (-(aeval y (G i))) * hu

theorem exists_newton_sequence (I : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (c : C) (hc : IsUnit c)
    (y₀ : Fin m → C) (hd : (jacobian G y₀).det - c ∈ I) (hy : ∀ i, aeval y₀ (G i) ∈ I) :
    ∃ y : ℕ → Fin m → C, ∀ n, (∀ i, aeval (y n) (G i) ∈ I ^ (n + 1)) ∧ (∀ i, y n i - y₀ i ∈ I) := by
  have step : ∀ n (y : Fin m → C), ∃ y' : Fin m → C,
      ((∀ i, aeval y (G i) ∈ I ^ (n + 1)) ∧ ∀ i, y i - y₀ i ∈ I) →
      ((∀ i, aeval y' (G i) ∈ I ^ (n + 2)) ∧ ∀ i, y' i - y₀ i ∈ I) := by
    intro n y
    by_cases h : (∀ i, aeval y (G i) ∈ I ^ (n + 1)) ∧ ∀ i, y i - y₀ i ∈ I
    · have hd' : (jacobian G y).det - c ∈ I := by
        have := add_mem (det_jacobian_sub_mem_of_sub_mem I G y₀ y h.2) hd
        simpa using this
      obtain ⟨y', h1, h2⟩ := exists_newton_step I G c hc y hd' n h.1
      refine ⟨y', fun _ => ⟨h1, fun i => ?_⟩⟩
      have := add_mem (Ideal.pow_le_self (Nat.succ_ne_zero n) (h2 i)) (h.2 i)
      simpa using this
    · exact ⟨y, fun h' => absurd h' h⟩
  choose f hf using step
  let y : ℕ → Fin m → C := fun n => Nat.rec y₀ f n
  have H : ∀ n, (∀ i, aeval (y n) (G i) ∈ I ^ (n + 1)) ∧ ∀ i, y n i - y₀ i ∈ I := by
    intro n
    induction n with
    | zero => exact ⟨by simpa [y] using hy, by simp [y]⟩
    | succ n ih => exact hf n (y n) ih
  exact ⟨y, H⟩

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_newton_solution_of_coeff_le {e m : ℕ} (G : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) v.integer))
    (y₀ : Fin m → MvPolynomial (Fin e) v.integer) (c : v.integer) (hc : IsUnit c) (l : ℝ≥0) (hl : l < 1)
    (h0 : ∀ i d, v ((((aeval y₀ (G i) : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l)
    (hd : ∀ d, v (((((jacobian G y₀).det - C c : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l)
    (ϖ : v.integer) (hϖ : ϖ ≠ 0) :
    ∃ y₁ : Fin m → MvPolynomial (Fin e) v.integer, (∀ i, ∃ q, aeval y₁ (G i) = C ϖ * q) ∧
      (∀ i d, v ((((y₁ i - y₀ i).coeff d) : v.integer) : K) ≤ l) ∧
      ∀ d, v (((((jacobian G y₁).det - C c : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l := by
  classical
  let s : Finset (MvPolynomial (Fin e) v.integer) :=
    insert ((jacobian G y₀).det - C c) (Finset.univ.image fun i => aeval y₀ (G i))
  let I : Ideal (MvPolynomial (Fin e) v.integer) := Ideal.span s
  have hs : ∀ p ∈ (s : Set (MvPolynomial (Fin e) v.integer)), ∀ d, v ((p.coeff d : v.integer) : K) ≤ l := by
    intro p hp
    simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hp
    rcases hp with rfl | ⟨i, -, rfl⟩
    exacts [hd, h0 i]
  have hI : ∀ p ∈ I, ∀ d, v ((p.coeff d : v.integer) : K) ≤ l := valuation_coeff_le_of_mem_span v _ l hs
  have hrad : I ≤ (Ideal.span {(C ϖ : MvPolynomial (Fin e) v.integer)}).radical := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨N, hN⟩ := exists_prod_eq_C_mul_of_coeff_lt_one v (fun _ : Unit => g) (fun _ d => (hs g hg d).trans_lt hl) ϖ hϖ
    obtain ⟨q, hq⟩ := hN fun _ => ()
    refine ⟨N, Ideal.mem_span_singleton.2 ⟨q, ?_⟩⟩
    rw [← hq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad ⟨s, rfl⟩
  have hdI : (jacobian G y₀).det - C c ∈ I := Ideal.subset_span (by simp [s])
  obtain ⟨y, hy⟩ := exists_newton_sequence I G (C c) (hc.map C) y₀ hdI
    (fun i => Ideal.subset_span (by
      simp only [s, Finset.coe_insert, Finset.coe_image]
      exact Or.inr ⟨i, by simp, rfl⟩))
  refine ⟨y n, fun i => ?_, fun i => hI _ ((hy n).2 i), hI _ ?_⟩
  · exact Ideal.mem_span_singleton.1 (hn (Ideal.pow_le_pow_right (Nat.le_succ n) ((hy n).1 i)))
  · have := add_mem (det_jacobian_sub_mem_of_sub_mem I G y₀ (y n) (hy n).2) hdI
    simpa using this

end

section
variable {A : Type*} [CommRing A] {m : ℕ}

theorem exists_adjugate_jacobian_mul_aeval_add_eq (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → A)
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

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_lt_one_valuation_coeff_le {σ ι : Type*} [Fintype ι] (a : ι → MvPolynomial σ v.integer)
    (ha : ∀ i d, v (((a i).coeff d : v.integer) : K) < 1) :
    ∃ l : ℝ≥0, l < 1 ∧ ∀ i d, v (((a i).coeff d : v.integer) : K) ≤ l := by
  classical
  refine ⟨Finset.univ.sup fun i => (a i).support.sup fun d => v (((a i).coeff d : v.integer) : K),
    (Finset.sup_lt_iff zero_lt_one).2 fun i _ => (Finset.sup_lt_iff zero_lt_one).2 fun d _ => ha i d,
    fun i d => ?_⟩
  by_cases hd : d ∈ (a i).support
  · exact le_trans (Finset.le_sup (f := fun d => v (((a i).coeff d : v.integer) : K)) hd)
      (Finset.le_sup (f := fun i => (a i).support.sup fun d => v (((a i).coeff d : v.integer) : K))
        (Finset.mem_univ i))
  · rw [notMem_support_iff.1 hd]; simp

theorem exists_newton_solution_truncatedSystem {κ' : Type u} [Field κ'] {e : ℕ} [Algebra κ' (MvPolynomial (Fin e) v.integer)]
    (P : HenselianFunctions.ImplicitPresentation κ' (spanSmallConstants v v.integer e)) (μ : v.integer) (hμ : μ ≠ 0) :
    ∃ (l : ℝ≥0) (c : v.integer) (M : ℕ) (y₁ : Fin P.m → MvPolynomial (Fin e) v.integer),
      l < 1 ∧ IsUnit c ∧ 1 ≤ M ∧ l ^ (M + 1) ≤ v (μ : K) ^ 3 ∧
      (∀ j, ∃ q, aeval y₁ (truncatedSystem P M j) = C (μ ^ 4) * q) ∧
      (∀ i d, v ((((y₁ i - P.y₀ i).coeff d) : v.integer) : K) ≤ l) ∧
      (∀ a i d, v ((((y₁ (P.arg a i)).coeff d) : v.integer) : K) ≤ l) ∧
      ∀ d, v (((((jacobian (truncatedSystem P M) y₁).det - C c : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l := by
  classical
  set y₀' := Sum.elim P.y₀ fun a => algebraMap κ' (MvPolynomial (Fin e) v.integer) (P.φ a 0)
  set D := (Matrix.of fun (j a : Fin P.m) =>
        aeval y₀' (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval y₀' (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ' (MvPolynomial (Fin e) v.integer)
            (P.φ l (Finsupp.single i 1)) else 0).det with hD
  obtain ⟨u, hu⟩ := P.hJ
  obtain ⟨c, hc, hcd⟩ := exists_isUnit_valuation_coeff_sub_C_lt_one v D u ((mem_spanSmallConstants_iff v v.integer le_rfl _).1 hu)
  obtain ⟨l₁, hl₁, hb₁⟩ := exists_lt_one_valuation_coeff_le v (fun ai : (Σ a : Fin P.r, Fin (P.n a)) => P.y₀ (P.arg ai.1 ai.2))
    fun ai => (mem_spanSmallConstants_iff v v.integer le_rfl _).1 (P.harg ai.1 ai.2)
  obtain ⟨l₂, hl₂, hb₂⟩ := exists_lt_one_valuation_coeff_le v (fun j => aeval y₀' (P.G j))
    fun j => (mem_spanSmallConstants_iff v v.integer le_rfl _).1 (P.hG j)
  obtain ⟨l₃, hl₃, hb₃⟩ := exists_lt_one_valuation_coeff_le v (fun _ : Unit => D - C c) fun _ => hcd
  set l := max l₁ (max l₂ l₃)
  have hl : l < 1 := max_lt hl₁ (max_lt hl₂ hl₃)
  have hμK : (μ : K) ≠ 0 := fun e => hμ (Subtype.ext e)
  have hv : 0 < v (μ : K) ^ 3 := pow_pos (pos_iff_ne_zero.2 (by simpa using hμK)) 3
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hv hl
  set M := N + 1
  have hlM : l ^ (M + 1) ≤ v (μ : K) ^ 3 :=
    (pow_le_pow_of_le_one (by positivity) hl.le (by omega)).trans hN.le
  obtain ⟨hr, hdt⟩ := truncatedSystem_valuation_coeff_le v P l c (fun a i d => (hb₁ ⟨a, i⟩ d).trans (le_max_left _ _))
    (fun j d => (hb₂ j d).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun d => (hb₃ () d).trans ((le_max_right _ _).trans (le_max_right _ _))) M (by omega)
  obtain ⟨y₁, h1, h2, h3⟩ := exists_newton_solution_of_coeff_le v (truncatedSystem P M) P.y₀ c hc l hl hr hdt (μ ^ 4) (pow_ne_zero 4 hμ)
  refine ⟨l, c, M, y₁, hl, hc, by omega, hlM, h1, h2, fun a i d => ?_, h3⟩
  have e1 : y₁ (P.arg a i) = (y₁ (P.arg a i) - P.y₀ (P.arg a i)) + P.y₀ (P.arg a i) := by ring
  rw [e1, MvPolynomial.coeff_add_apply, Subring.coe_add]
  exact (v.map_add _ _).trans (max_le (h2 _ d) ((hb₁ ⟨a, i⟩ d).trans (le_max_left _ _)))

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem scaleVariables_C {σ : Type*} (ν c : v.integer) :
    (scaleVariables ν : MvPolynomial σ v.integer →ₐ[v.integer] _).toRingHom (C c) = C c := by
  simp [scaleVariables]

theorem exists_overconvergent_truncatedSystem {κ' : Type u} [Field κ'] {e : ℕ} [Algebra κ' (MvPolynomial (Fin e) v.integer)]
    (P : HenselianFunctions.ImplicitPresentation κ' (spanSmallConstants v v.integer e)) (μ : v.integer) (hμ : μ ≠ 0) (hμ1 : v (μ : K) < 1) :
    ∃ (l : ℝ≥0) (c : v.integer) (M : ℕ) (y₁ : Fin P.m → MvPolynomial (Fin e) v.integer),
      l < 1 ∧ IsUnit c ∧ 1 ≤ M ∧ l ^ (M + 1) ≤ v (μ : K) ^ 3 ∧
      (∀ i d, v ((((y₁ i - P.y₀ i).coeff d) : v.integer) : K) ≤ l) ∧
      (∀ a i d, v ((((y₁ (P.arg a i)).coeff d) : v.integer) : K) ≤ l) ∧
      (∀ d, v (((((jacobian (truncatedSystem P M) y₁).det - C c : MvPolynomial (Fin e) v.integer)).coeff d : v.integer) : K) ≤ l) ∧
      ∃ θ : ℝ≥0, θ < 1 ∧ ∀ ν : v.integer, θ < v (ν : K) →
        ∃ H : Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer),
          (∀ i d d', v (((((H i - C (C c) * X i).coeff d).coeff d') : v.integer) : K) < 1) ∧
          ∀ i, ∑ j, C ((jacobian (truncatedSystem P M) y₁).adjugate i j) *
            aeval (fun l => C (y₁ l) + C (C (μ ^ 2)) * X l :
              Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer)) (truncatedSystem P M j)
            = C (C (μ ^ 2)) * MvPolynomial.map
                (scaleVariables ν : MvPolynomial (Fin e) v.integer →ₐ[v.integer] _).toRingHom (H i) := by
  classical
  obtain ⟨l, c, M, y₁, hl, hc, hM, hlM, hdiv, h2, h3, h4⟩ := exists_newton_solution_truncatedSystem v P μ hμ
  refine ⟨l, c, M, y₁, hl, hc, hM, hlM, h2, h3, h4, ?_⟩
  set π : MvPolynomial (Fin e) v.integer := C (μ ^ 2)
  choose S hS using exists_adjugate_jacobian_mul_aeval_add_eq (truncatedSystem P M) y₁ π fun i => by
    obtain ⟨q, hq⟩ := hdiv i
    exact ⟨q, by rw [hq]; simp only [π, ← map_mul]; ring_nf⟩
  set Q : Fin P.m → MvPolynomial (Fin P.m) (MvPolynomial (Fin e) v.integer) := fun i =>
    C ((jacobian (truncatedSystem P M) y₁).det - C c) * X i + C π * S i
  have hμ2 : v (((μ ^ 2 : v.integer)) : K) < 1 := by
    rw [SubmonoidClass.coe_pow, map_pow]; exact pow_lt_one₀ (by positivity) hμ1 (by norm_num)
  set θ₀ : ℝ≥0 := max l (v (((μ ^ 2 : v.integer)) : K))
  have hθ₀ : θ₀ < 1 := max_lt hl hμ2
  have hQ : ∀ i d d', v (((((Q i).coeff d).coeff d') : v.integer) : K) ≤ θ₀ := by
    intro i d d'
    simp only [Q, MvPolynomial.coeff_add_apply, coeff_C_mul, coeff_X, π]
    rw [Subring.coe_add]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [mul_one]; exact (h4 d').trans (le_max_left _ _)
      · simp
    · rw [Subring.coe_mul, map_mul]
      exact (mul_le_of_le_one_right bot_le ((S i).coeff d |>.coeff d').2).trans (le_max_right _ _)
  choose θi hθi hre using fun i => exists_map_scaleVariables_eq_of_coeff_le v (Q i) θ₀ hθ₀ (hQ i)
  refine ⟨Finset.univ.sup θi, (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hθi i, fun ν hν => ?_⟩
  choose Q' hQ'1 hQ'2 using fun i => hre i ν (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hν)
  refine ⟨fun i => C (C c) * X i + Q' i, fun i d d' => by simpa using hQ'1 i d d', fun i => ?_⟩
  rw [hS i, map_add, ← hQ'2 i, map_mul, map_C, map_X, scaleVariables_C]
  simp only [Q, map_sub]
  ring

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence
