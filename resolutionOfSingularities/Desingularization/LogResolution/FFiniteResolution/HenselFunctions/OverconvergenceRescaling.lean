import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.AdicCompletionRepresentative
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence

section

noncomputable def scaleVariables {V σ : Type*} [CommRing V] (ν : V) : MvPolynomial σ V →ₐ[V] MvPolynomial σ V :=
  aeval fun i => C ν * X i

theorem scaleVariables_monomial {V σ : Type*} [CommRing V] (ν : V) (d : σ →₀ ℕ) (a : V) :
    scaleVariables ν (monomial d a) = monomial d (ν ^ d.degree * a) := by
  rw [scaleVariables, aeval_monomial, monomial_eq, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_eq, map_mul, map_pow]
  ring

theorem coeff_scaleVariables {V σ : Type*} [CommRing V] (ν : V) (p : MvPolynomial σ V) (d : σ →₀ ℕ) :
    (scaleVariables ν p).coeff d = ν ^ d.degree * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [scaleVariables_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, hp, hq, mul_add]

theorem exists_mvPolynomial_forall_coeff {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) (P : (σ →₀ ℕ) → R → Prop)
    (h0 : ∀ d, p.coeff d = 0 → P d 0) (h : ∀ d ∈ p.support, ∃ x, P d x) :
    ∃ p' : MvPolynomial σ R, ∀ d, P d (p'.coeff d) := by
  classical
  choose! f hf using h
  refine ⟨∑ d ∈ p.support, monomial d (f d), fun d => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hd
  · exact hf d hd
  · exact h0 d (notMem_support_iff.1 hd)

theorem exists_radius_lt_mul_pow (θ b : ℝ≥0) (h : θ < b) (N : ℕ) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ t : ℝ≥0, θ₁ < t → t ≤ 1 → ∀ n ≤ N, θ < b * t ^ n := by
  have hc : ContinuousAt (fun t : ℝ≥0 => b * t ^ N) 1 := by fun_prop
  have he : ∀ᶠ t in nhds (1 : ℝ≥0), θ < b * t ^ N := hc.eventually (lt_mem_nhds (by simpa using h))
  obtain ⟨θ₁, h1, h2⟩ := exists_Ioc_subset_of_mem_nhds he ⟨0, zero_lt_one⟩
  refine ⟨θ₁, h1, fun t ht ht1 n hn => lt_of_lt_of_le (h2 ⟨ht, ht1⟩) ?_⟩
  exact mul_le_mul_right (pow_le_pow_of_le_one (by positivity) ht1 hn) b

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem exists_valuation_lt_one_eq_mul (a b : v.integer) (h : v (a : K) < v (b : K)) :
    ∃ x : v.integer, v (x : K) < 1 ∧ a = b * x := by
  have hb : v (b : K) ≠ 0 := (lt_of_le_of_lt bot_le h).ne'
  have hb' : (b : K) ≠ 0 := fun e => hb (by simp [e])
  have : v ((a : K) / b) < 1 := by
    rw [map_div₀, div_lt_one (pos_iff_ne_zero.2 hb)]; exact h
  refine ⟨⟨(a : K) / b, this.le⟩, this, Subtype.ext ?_⟩
  simp only [Subring.coe_mul]
  field_simp

theorem exists_radius_eq_C_mul_scaleVariables {σ : Type*} (p : MvPolynomial σ v.integer) (θ : ℝ≥0) (ϖ : v.integer)
    (hp : ∀ d, v ((p.coeff d : v.integer) : K) ≤ θ) (hθ : θ < v (ϖ : K)) :
    ∃ θ₁ : ℝ≥0, θ₁ < 1 ∧ ∀ ν : v.integer, θ₁ < v (ν : K) →
      ∃ p' : MvPolynomial σ v.integer, (∀ d, v ((p'.coeff d : v.integer) : K) < 1) ∧ p = C ϖ * scaleVariables ν p' := by
  obtain ⟨θ₁, h1, h2⟩ := exists_radius_lt_mul_pow θ _ hθ p.totalDegree
  refine ⟨θ₁, h1, fun ν hν => ?_⟩
  obtain ⟨p', hp'⟩ := exists_mvPolynomial_forall_coeff p
    (fun d x => v (x : K) < 1 ∧ p.coeff d = ϖ * ν ^ d.degree * x) (fun d hd => by simp [hd])
    (fun d hd => exists_valuation_lt_one_eq_mul v _ _ (by
      have := h2 _ hν ν.2 d.degree (le_totalDegree hd)
      simpa using lt_of_le_of_lt (hp d) this))
  refine ⟨p', fun d => (hp' d).1, MvPolynomial.ext _ _ fun d => ?_⟩
  rw [coeff_C_mul, coeff_scaleVariables, (hp' d).2, mul_assoc]

end

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem mem_spanSmallConstants (R : Subring K) {e : ℕ} (p : MvPolynomial (Fin e) R)
    (h : ∀ d, v ((p.coeff d : R) : K) < 1) : p ∈ spanSmallConstants v R e := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [monomial_eq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, h d, rfl⟩)

theorem norm_eval₂_le_one {A : Type u} {σ : Type*} [CommRing A] (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (w : σ → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (q : MvPolynomial σ A) : ‖eval₂ π w q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hπ a
  | add p q hp hq =>
    rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p k hp =>
    rw [eval₂_mul, eval₂_X, norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) (hw k)

theorem isAdmissible_evalPoint (R : Subring K) (hR : R ≤ v.integer) {e : ℕ} (Q : R →+* F)
    (hQ : ∀ r : R, ‖Q r‖₊ = v (r : K)) (s : Fin e → F) (hs : ∀ i, ‖s i‖ ≤ 1) :
    IsAdmissible (spanSmallConstants v R e) (evalPoint Q s) := by
  have h1 : ∀ a, ‖evalPoint Q s a‖ ≤ 1 := norm_eval₂_le_one Q (fun r => by
    have : ‖Q r‖₊ ≤ 1 := hQ r ▸ hR r.2
    exact this) s hs
  refine ⟨h1, fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    have : ‖Q r‖₊ < 1 := hQ r ▸ hr
    rw [evalPoint, eval₂Hom_C]; exact this
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (h1 a) (norm_nonneg _) hx

omit [IsUltrametricDist F] in
theorem evalPoint_scaleVariables {V : Type u} [CommRing V] {e : ℕ} (P : V →+* F) (s : Fin e → F) (ν : V)
    (p : MvPolynomial (Fin e) V) : evalPoint P s (scaleVariables ν p) = evalPoint P (fun i => P ν * s i) p := by
  show (evalPoint P s).comp (scaleVariables ν : MvPolynomial (Fin e) V →ₐ[V] _).toRingHom p = _
  congr 1
  ext <;> simp [evalPoint, scaleVariables]

omit [IsUltrametricDist F] in
theorem evalPoint_map {V R : Type u} [CommRing V] [CommRing R] {e : ℕ} (P : V →+* F) (s : Fin e → F)
    (φ : R →+* V) (p : MvPolynomial (Fin e) R) : evalPoint P s (MvPolynomial.map φ p) = evalPoint (P.comp φ) s p := by
  simp [evalPoint]

theorem exists_map_eq_of_coeff_mem_range {B B' σ : Type*} [CommRing B] [CommRing B'] (φ : B' →+* B) (p : MvPolynomial σ B)
    (h : ∀ d ∈ p.support, ∃ x, φ x = p.coeff d) : ∃ p', MvPolynomial.map φ p' = p := by
  choose! g hg using h
  refine ⟨∑ d ∈ p.support, monomial d (g d), ?_⟩
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [map_monomial, hg d hd]

end

def HasCaptureDecomposition : Prop := ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (κ : Subfield K)
  (hκ : ∀ c ∈ κ, c ≠ 0 → v c = 1) (F : Type u) [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (e : ℕ)
  (f : (MvPolynomial (Fin e) v.integer →+* F) → F),
  (∃ a₀, IsRepresentableModOn κ v.integer (toSubring_le_integer_of_valuation_eq_one v κ hκ) (spanSmallConstants v v.integer e) f a₀) →
  ∀ μ : v.integer, μ ≠ 0 → v (μ : K) < 1 →
  ∃ (g : MvPolynomial (Fin e) v.integer) (θ : ℝ≥0), θ < 1 ∧ ∀ ν : v.integer, θ < v (ν : K) →
    ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
    ∀ (R : Subring K) (hR : R ≤ v.integer) (hκR : κ.toSubring ≤ R), (↑S : Set K) ⊆ R →
      ∃ (f'' : (MvPolynomial (Fin e) R →+* F) → F) (b : MvPolynomial (Fin e) R),
        IsRepresentableModOn κ R hκR (spanSmallConstants v R e) f'' b ∧
        ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) →
          f (evalPoint P s) = evalPoint P s g + P μ * f'' (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i)

theorem hasOverconvergenceRescaling_of_hasCaptureDecomposition (hC : HasCaptureDecomposition.{u}) : HasOverconvergenceRescaling.{u} := by
  intro K _ v κ hκ F _ _ _ _ e f hf P₀ s₀ θ ϖ hP₀ hs₀ hθ hϖ ⟨t, ht0, ht1⟩
  classical
  let τ : v.integer := ⟨t, ht1.le⟩
  have hϖ0 : 0 < v (ϖ : K) := lt_of_le_of_lt bot_le hϖ
  have hμϖ : v ((ϖ * τ : v.integer) : K) < v (ϖ : K) := by
    rw [Subring.coe_mul, map_mul]; exact mul_lt_of_lt_one_right hϖ0 ht1
  have hμ1 : v ((ϖ * τ : v.integer) : K) < 1 := hμϖ.trans_le ϖ.2
  have hμ0 : ϖ * τ ≠ 0 := mul_ne_zero (fun h => by simp [h] at hϖ0) fun h => ht0 (congrArg Subtype.val h)
  obtain ⟨g, θ₁, hθ₁, hcap⟩ := hC K v κ hκ F e f hf (ϖ * τ) hμ0 hμ1
  have hg : ∀ d, v ((g.coeff d : v.integer) : K) ≤ max θ (v ((ϖ * τ : v.integer) : K)) := by
    obtain ⟨S, hS1, hS2⟩ := hcap 1 (by simpa using hθ₁)
    obtain ⟨f'', b, hf'', heq⟩ := hS2 v.integer le_rfl (toSubring_le_integer_of_valuation_eq_one v κ hκ) fun x hx => hS1 x hx
    have h := heq P₀ s₀ hP₀ hs₀.1
    letI := algebraSubfieldMvPolynomial κ v.integer (toSubring_le_integer_of_valuation_eq_one v κ hκ) e
    have hring := closedUnderRingOperations_forall (↥κ) (MvPolynomial (Fin e) v.integer) F (spanSmallConstants v v.integer e)
    have hadm : IsAdmissible (spanSmallConstants v v.integer e) (evalPoint (P₀.comp (Subring.inclusion (le_refl v.integer)))
        fun i => P₀ 1 * s₀ i) :=
      isAdmissible_evalPoint v v.integer le_rfl _ (fun r => hP₀ _) _ fun i => by
        rw [map_one, one_mul]; exact hs₀.1 i
    have hb1 := (hring.2.2.2.2.1 f'' b hf'' _ hadm).2
    intro d
    rw [← hP₀, ← hP₀, ← NNReal.coe_le_coe, NNReal.coe_max, coe_nnnorm, coe_nnnorm]
    refine (hs₀.2 g d).trans ?_
    rw [← sub_eq_iff_eq_add.2 h, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · have : (‖f (evalPoint P₀ s₀)‖₊ : ℝ) ≤ θ := by exact_mod_cast hθ
      simpa using this
    · rw [norm_neg, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hb1
  obtain ⟨θ₂, hθ₂, hpr⟩ := exists_radius_eq_C_mul_scaleVariables v g _ ϖ hg (max_lt hϖ hμϖ)
  refine ⟨max θ₁ θ₂, max_lt hθ₁ hθ₂, fun ν hν => ?_⟩
  obtain ⟨g', hg'1, hg'2⟩ := hpr ν (lt_of_le_of_lt (le_max_right _ _) hν)
  obtain ⟨S, hS1, hS2⟩ := hcap ν (lt_of_le_of_lt (le_max_left _ _) hν)
  refine ⟨insert t (S ∪ g'.support.image fun d => ((g'.coeff d : v.integer) : K)), ?_, fun R hR hκR hS => ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | hx | ⟨d, -, rfl⟩
    exacts [ht1.le, hS1 x hx, (g'.coeff d).2]
  obtain ⟨f'', b, hf'', heq⟩ := hS2 R hR hκR fun x hx => hS (by simp [Finset.mem_coe.1 hx])
  obtain ⟨gR, hgR⟩ := exists_map_eq_of_coeff_mem_range (Subring.inclusion hR) g' fun d hd =>
    ⟨⟨_, hS (by simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_union, Set.mem_image, Finset.mem_coe]; exact Or.inr (Or.inr ⟨d, hd, rfl⟩))⟩, rfl⟩
  let τR : R := ⟨t, hS (by simp)⟩
  letI := algebraSubfieldMvPolynomial κ R hκR e
  have hring := closedUnderRingOperations_forall (↥κ) (MvPolynomial (Fin e) R) F (spanSmallConstants v R e)
  obtain ⟨hconst, hops, hres, -, -, -⟩ := hring
  have h3 := (hops _ _ _ _ (hconst (C τR)) hf'').2.1
  have h4 := (hops _ _ _ _ (hconst gR) h3).1
  have hgRm : gR ∈ spanSmallConstants v R e := mem_spanSmallConstants v R gR fun d => by
    have := hg'1 d
    rw [← hgR, coeff_map] at this
    exact this
  have hτm : (C τR : MvPolynomial (Fin e) R) ∈ spanSmallConstants v R e := Ideal.subset_span ⟨τR, ht1, rfl⟩
  have h5 := hres _ _ 0 h4 (by rw [sub_zero]; exact add_mem hgRm (Ideal.mul_mem_right _ _ hτm))
  refine ⟨_, h5, fun P s hP hs => ?_⟩
  rw [heq P s hP hs, hg'2, map_mul, evalPoint_scaleVariables, ← hgR, evalPoint_map]
  have e1 : evalPoint P s (C ϖ) = P ϖ := by simp [evalPoint]
  have e2 : (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i) (C τR) = P τ := by
    simp only [evalPoint, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply]
    rfl
  rw [e1, e2, map_mul]
  ring

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence
