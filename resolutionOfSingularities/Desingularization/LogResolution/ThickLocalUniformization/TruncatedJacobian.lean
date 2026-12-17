import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.ThickLocalUniformization.FirstOrderExpansion
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

noncomputable def mvPolynomialWithCoeffsIn (L : Subfield Ω) (τ : Type) : Subring (MvPolynomial τ Ω) := (map L.subtype : MvPolynomial τ L →+* _).range

theorem C_mem_mvPolynomialWithCoeffsIn {τ : Type} {x : Ω} (h : x ∈ L) : (C x : MvPolynomial τ Ω) ∈ mvPolynomialWithCoeffsIn L τ := ⟨C ⟨x, h⟩, by simp⟩
theorem X_mem_mvPolynomialWithCoeffsIn {τ : Type} (i : τ) : (X i : MvPolynomial τ Ω) ∈ mvPolynomialWithCoeffsIn L τ := ⟨X i, by simp⟩
theorem coeff_mem_of_mem_mvPolynomialWithCoeffsIn {τ : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (d) : coeff d P ∈ L := by
  obtain ⟨Q, rfl⟩ := h; rw [coeff_map]; exact (coeff d Q).2
theorem pderiv_mem_mvPolynomialWithCoeffsIn {τ : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (i : τ) : pderiv i P ∈ mvPolynomialWithCoeffsIn L τ := by
  obtain ⟨Q, rfl⟩ := h; exact ⟨pderiv i Q, (pderiv_map).symm⟩
theorem aeval_mem_mvPolynomialWithCoeffsIn {τ τ' : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (u : τ → MvPolynomial τ' Ω)
    (hu : ∀ i, u i ∈ mvPolynomialWithCoeffsIn L τ') : aeval u P ∈ mvPolynomialWithCoeffsIn L τ' := by
  obtain ⟨Q, rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C x => simpa using C_mem_mvPolynomialWithCoeffsIn x.2
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hu i)
theorem eval_mem_of_mem_mvPolynomialWithCoeffsIn {τ : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (v : τ → Ω) (hv : ∀ i, v i ∈ L) : eval v P ∈ L := by
  obtain ⟨Q, rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C x => simp
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hv i)
theorem chainRuleValue_mem {ι : Type} [Fintype ι] {m : ℕ} {P : MvPolynomial ι Ω} (h : P ∈ mvPolynomialWithCoeffsIn L ι) (v : ι → Ω) (hv : ∀ i, v i ∈ L)
    (ℓ : ι → Fin m → Ω) (hl : ∀ i a, ℓ i a ∈ L) (a : Fin m) : chainRuleValue v ℓ P a ∈ L :=
  sum_mem fun i _ => mul_mem (eval_mem_of_mem_mvPolynomialWithCoeffsIn (pderiv_mem_mvPolynomialWithCoeffsIn h i) v hv) (hl i a)

theorem det_mem_and_adjugate_mem {m : ℕ} (A : Matrix (Fin m) (Fin m) Ω) (h : ∀ i j, A i j ∈ L) :
    A.det ∈ L ∧ ∀ i j, A.adjugate i j ∈ L := by
  let A' : Matrix (Fin m) (Fin m) L := Matrix.of fun i j => ⟨A i j, h i j⟩
  have e : A = L.subtype.mapMatrix A' := by ext i j; rfl
  rw [e, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨(A'.det).2, fun i j => (A'.adjugate i j).2⟩

variable (S : PowerSeriesSystem κ L)

noncomputable def truncatedSeries (M : ℕ) (l : Fin S.r) : MvPolynomial (Fin (S.n l)) Ω :=
  ∑ d ∈ box (S.n l) M, monomial d (S.φ l d : Ω)
noncomputable def mappedEquation (k : Fin S.m) : MvPolynomial (Fin S.m ⊕ Fin S.r) Ω := map L.subtype (S.G k)
noncomputable def truncatedValues (M : ℕ) (t : Fin S.m → Ω) : Fin S.m ⊕ Fin S.r → Ω :=
  Sum.elim t fun l => eval (t ∘ S.arg l) (truncatedSeries S M l)
noncomputable def truncatedLinearTerms (M : ℕ) (t : Fin S.m → Ω) : Fin S.m ⊕ Fin S.r → Fin S.m → Ω :=
  Sum.elim (fun i => Pi.single i 1) fun l => chainRuleValue (t ∘ S.arg l) (fun i => Pi.single (S.arg l i) 1) (truncatedSeries S M l)
noncomputable def truncatedJacobian (M : ℕ) (t : Fin S.m → Ω) : Matrix (Fin S.m) (Fin S.m) Ω :=
  Matrix.of fun k a => chainRuleValue (truncatedValues S M t) (truncatedLinearTerms S M t) (mappedEquation S k) a

theorem truncatedSeries_mem_mvPolynomialWithCoeffsIn (hκ : κ ≤ L) (M : ℕ) (l : Fin S.r) : truncatedSeries S M l ∈ mvPolynomialWithCoeffsIn L _ :=
  sum_mem fun d _ => ⟨monomial d ⟨_, hκ (S.φ l d).2⟩, by simp⟩
theorem mappedEquation_mem_mvPolynomialWithCoeffsIn (k : Fin S.m) : mappedEquation S k ∈ mvPolynomialWithCoeffsIn L _ := ⟨_, rfl⟩
theorem piSingle_one_apply_mem {m : ℕ} (i a : Fin m) : (Pi.single i (1 : Ω) : Fin m → Ω) a ∈ L := by
  rw [Pi.single_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem truncatedValues_mem (hκ : κ ≤ L) (M : ℕ) (t : Fin S.m → Ω) (ht : ∀ i, t i ∈ L) (x) : truncatedValues S M t x ∈ L := by
  rcases x with i | l
  · exact ht i
  · exact eval_mem_of_mem_mvPolynomialWithCoeffsIn (truncatedSeries_mem_mvPolynomialWithCoeffsIn S hκ M l) _ fun i => ht _
theorem truncatedJacobian_mem (hκ : κ ≤ L) (M : ℕ) (t : Fin S.m → Ω) (ht : ∀ i, t i ∈ L) (k a) : truncatedJacobian S M t k a ∈ L := by
  refine chainRuleValue_mem (mappedEquation_mem_mvPolynomialWithCoeffsIn S k) _ (truncatedValues_mem S hκ M t ht) _ (fun x a => ?_) a
  rcases x with i | l
  · exact piSingle_one_apply_mem i a
  · exact chainRuleValue_mem (truncatedSeries_mem_mvPolynomialWithCoeffsIn S hκ M l) _ (fun i => ht _) _ (fun i a => piSingle_one_apply_mem _ a) a

theorem continuous_eval_comp {τ X : Type*} [TopologicalSpace X] (P : MvPolynomial τ Ω) {f : X → τ → Ω} (hf : Continuous f) :
    Continuous fun x => eval (f x) P := (continuous_eval P).comp hf

theorem continuous_truncatedValues (M : ℕ) : Continuous (truncatedValues S M) := by
  refine continuous_pi fun x => ?_
  rcases x with i | l
  · exact continuous_apply i
  · exact continuous_eval_comp _ (continuous_pi fun i => continuous_apply _)

theorem continuous_truncatedJacobian (M : ℕ) : Continuous (truncatedJacobian S M) := by
  refine continuous_pi fun k => continuous_pi fun a => ?_
  show Continuous fun t => ∑ x, eval (truncatedValues S M t) (pderiv x (mappedEquation S k)) * truncatedLinearTerms S M t x a
  refine continuous_finsetSum _ fun x _ => (continuous_eval_comp _ (continuous_truncatedValues S M)).mul ?_
  rcases x with i | l
  · exact continuous_const
  · show Continuous fun t : Fin S.m → Ω => ∑ i, eval (t ∘ S.arg l) (pderiv i (truncatedSeries S M l)) *
      (Pi.single (S.arg l i) (1 : Ω) : Fin S.m → Ω) a
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_comp _ (continuous_pi fun i => continuous_apply _)).mul continuous_const

theorem eval_truncatedSeries (M : ℕ) (l : Fin S.r) (z : Fin (S.n l) → Ω) :
    eval z (truncatedSeries S M l) = ∑ d ∈ box (S.n l) M, (S.φ l d : Ω) * ∏ i, z i ^ d i := by
  simp only [truncatedSeries, map_sum, eval_monomial]
  exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]

theorem eval_pderiv_truncatedSeries (M : ℕ) (l : Fin S.r) (z : Fin (S.n l) → Ω) (i : Fin (S.n l)) :
    eval z (pderiv i (truncatedSeries S M l)) = ∑ d ∈ box (S.n l) M,
      ((S.φ l d : Ω) * (d i : Ω)) * ∏ i', z i' ^ ((d - Finsupp.single i 1 : Fin (S.n l) →₀ ℕ) i') := by
  simp only [truncatedSeries, map_sum, pderiv_monomial, eval_monomial]
  exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]

variable [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem tendsto_truncatedValues (hc : ∀ c : κ, ‖(c : Ω)‖ ≤ 1) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : Fin S.m → Ω)
    (hy : ∀ l i, ‖y (S.arg l i)‖ ≤ θ) :
    Tendsto (fun M => truncatedValues S M y) atTop (𝓝 (Sum.elim y (S.seriesValue y))) := by
  refine tendsto_pi_nhds.2 fun x => ?_
  rcases x with i | l
  · exact tendsto_const_nhds
  · simp only [truncatedValues, Sum.elim_inr, eval_truncatedSeries]
    exact (summable_mul_prod_pow_of_norm_le h0.le h1 (fun d => (S.φ l d : Ω)) (fun d => hc _) (y ∘ S.arg l) (hy l)).hasSum.comp (tendsto_box_atTop _)

theorem tendsto_truncatedJacobian (hc : ∀ c : κ, ‖(c : Ω)‖ ≤ 1) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : Fin S.m → Ω)
    (hy : ∀ l i, ‖y (S.arg l i)‖ ≤ θ) : Tendsto (fun M => truncatedJacobian S M y) atTop (𝓝 (S.jacobian y)) := by
  have hv := tendsto_truncatedValues S hc h0 h1 y hy
  have he : ∀ P : MvPolynomial (Fin S.m ⊕ Fin S.r) Ω, Tendsto (fun M => eval (truncatedValues S M y) P) atTop
      (𝓝 (eval (Sum.elim y (S.seriesValue y)) P)) := fun P => ((continuous_eval P).tendsto _).comp hv
  refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a => ?_
  simp only [truncatedJacobian, Matrix.of_apply, PowerSeriesSystem.jacobian, mappedEquation]
  conv => arg 1; ext M; rw [chainRuleValue, Fintype.sum_sum_type]
  simp only [pderiv_map, ← eval_map]
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun l _ => (he _).mul ?_)
  · have : ∀ M, ∑ i : Fin S.m, eval (truncatedValues S M y) (map L.subtype (pderiv (Sum.inl i) (S.G k))) * truncatedLinearTerms S M y (Sum.inl i) a =
        eval (truncatedValues S M y) (map L.subtype (pderiv (Sum.inl a) (S.G k))) := fun M => by
      rw [Finset.sum_eq_single a]
      · simp [truncatedLinearTerms]
      · intro b _ hb; simp [truncatedLinearTerms, Pi.single_apply, hb.symm]
      · simp
    simp only [this]
    exact he _
  · simp only [truncatedLinearTerms, Sum.elim_inr, chainRuleValue]
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases h : S.arg l i = a
    · simp only [if_pos h, h, Pi.single_eq_same, mul_one, eval_pderiv_truncatedSeries]
      exact (summable_coeff_mul_prod_pow_sub_single h0 h1 (fun d => (S.φ l d : Ω)) (fun d => hc _) (y ∘ S.arg l) (hy l) i).hasSum.comp (tendsto_box_atTop _)
    · simp only [if_neg h, Pi.single_eq_of_ne' h, mul_zero]
      exact tendsto_const_nhds

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
