import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.Overconvergence
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel

noncomputable def presAtZeroOfNearScalar {A : Type u} [CommRing A] (I : Ideal A) {m : ℕ}
    (H : Fin m → MvPolynomial (Fin m) A) (c u : A) (hu : u * c = 1)
    (hH : ∀ i d, (H i - C c * X i).coeff d ∈ I) : HenselSystem A I where
  m := m
  G := H
  y₀ := 0
  hG := fun i => by
    have := hH i 0
    simpa [aeval_zero, constantCoeff_eq, AddMonoidAlgebra.coeff_sub_apply] using this
  hJ := by
    refine ⟨u ^ m, ?_⟩
    have h := det_sub_det_mem I (Matrix.diagonal fun _ : Fin m => c) (jacobian H (0 : Fin m → A)) fun i j => by
      have h1 : aeval (0 : Fin m → A) (pderiv j (H i - C c * X i)) ∈ I := by
        rw [aeval_zero, constantCoeff_eq, coeff_pderiv]
        exact I.mul_mem_right _ (hH i _)
      have h2 : aeval (0 : Fin m → A) (pderiv j (C c * X i : MvPolynomial (Fin m) A))
          = Matrix.diagonal (fun _ : Fin m => c) i j := by
        rw [pderiv_C_mul, pderiv_X, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [map_sub, map_sub, h2] at h1
      exact h1
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    have := I.mul_mem_left (u ^ m) h
    rwa [mul_sub, ← mul_pow, hu, one_pow] at this

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

theorem mem_extendedMaximalIdeal_of_valuation_coeff_lt_one (R : Subring K) {e : ℕ} (p : MvPolynomial (Fin e) R)
    (h : ∀ d, v ((p.coeff d : R) : K) < 1) : p ∈ extendedMaximalIdeal v R e := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [monomial_eq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, h d, rfl⟩)

theorem hasSmallCoeffs_of_mem_extendedMaximalIdeal {e : ℕ} (p : MvPolynomial (Fin e) v.integer) (h : p ∈ extendedMaximalIdeal v v.integer e) :
    HasSmallCoeffs v p := by
  rw [MultivariateHensel.hasSmallCoeffs_iff_mem_map_C]
  refine (Ideal.span_le.2 ?_ : extendedMaximalIdeal v v.integer e ≤ _) h
  rintro _ ⟨r, hr, rfl⟩
  exact Ideal.mem_map_of_mem _ hr

theorem exists_isUnit_hasSmallCoeffs_sub_C {e : ℕ} (D u : MvPolynomial (Fin e) v.integer) (h : HasSmallCoeffs v (u * D - 1)) :
    ∃ c : v.integer, IsUnit c ∧ HasSmallCoeffs v (D - C c) := by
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
      HasSmallCoeffs v q ↔ MvPolynomial.map (Ideal.Quotient.mk (integerMaximalIdeal v)) q = 0 := fun q => by
    rw [MvPolynomial.ext_iff]
    exact forall_congr' fun d => by
      rw [coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem]; rfl
  have hu : IsUnit (MvPolynomial.map (Ideal.Quotient.mk (integerMaximalIdeal v)) D) := by
    rw [hz, map_sub, map_mul, map_one, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  obtain ⟨c, hc, hD⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨c, ?_, by rw [hz, map_sub, hD, map_C, sub_self]⟩
  rw [(Valuation.integer.integers v).isUnit_iff_valuation_eq_one]
  by_contra hne
  have hx : c ∈ integerMaximalIdeal v := lt_of_le_of_ne c.2 hne
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx] at hc
  exact not_isUnit_zero hc

theorem exists_map_eq_of_coeff_mem_range {B B' σ : Type*} [CommRing B] [CommRing B'] (φ : B' →+* B) (p : MvPolynomial σ B)
    (h : ∀ d ∈ p.support, ∃ x, φ x = p.coeff d) : ∃ p', MvPolynomial.map φ p' = p := by
  choose! g hg using h
  refine ⟨∑ d ∈ p.support, monomial d (g d), ?_⟩
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [map_monomial, hg d hd]

theorem exists_finset_forall_subring_exists_map_eq {ι σ τ : Type*} [Fintype ι] (p : ι → MvPolynomial τ (MvPolynomial σ v.integer)) :
    ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧ ∀ (R : Subring K) (hR : R ≤ v.integer), (↑S : Set K) ⊆ R →
      ∀ i, ∃ p', MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p' = p i := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (p i).support.biUnion fun d =>
    ((p i).coeff d).support.image fun d' => ((((p i).coeff d).coeff d' : v.integer) : K), ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_biUnion, Finset.mem_image] at hr
    obtain ⟨i, -, d, -, d', -, rfl⟩ := hr
    exact (((p i).coeff d).coeff d').2
  · intro R hR hS i
    refine exists_map_eq_of_coeff_mem_range _ _ fun d hd => exists_map_eq_of_coeff_mem_range _ _ fun d' hd' => ⟨⟨_, hS ?_⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨i, Finset.mem_univ _, d, hd, d', hd', rfl⟩

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_eval₂_le_one {A : Type u} {σ : Type*} [CommRing A] (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (w : σ → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (q : MvPolynomial σ A) : ‖eval₂ π w q‖ ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hπ a
  | add p q hp hq =>
    rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p k hp =>
    rw [eval₂_mul, eval₂_X, norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) (hw k)

theorem isAdmissiblePoint_evalPoint (R : Subring K) (hR : R ≤ v.integer) {e : ℕ} (Q : R →+* F)
    (hQ : ∀ r : R, ‖Q r‖₊ = v (r : K)) (s : Fin e → F) (hs : ∀ i, ‖s i‖ ≤ 1) :
    IsAdmissiblePoint (extendedMaximalIdeal v R e) (evalPoint Q s) := by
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
theorem evalPoint_comp_scaleVars {V : Type u} [CommRing V] {e : ℕ} (P : V →+* F) (s : Fin e → F) (ν : V) :
    (evalPoint P s).comp (scaleVars ν : MvPolynomial (Fin e) V →ₐ[V] _).toRingHom = evalPoint P fun i => P ν * s i := by
  ext <;> simp [evalPoint, scaleVars]

omit [IsUltrametricDist F] in
theorem evalPoint_comp_map {V R : Type u} [CommRing V] [CommRing R] {e : ℕ} (P : V →+* F) (s : Fin e → F)
    (φ : R →+* V) : (evalPoint P s).comp (MvPolynomial.map φ) = evalPoint (P.comp φ) s := by
  ext <;> simp [evalPoint]

omit [IsUltrametricDist F] in
theorem eval₂_aeval_affineSubst {A : Type u} [CommRing A] {m : ℕ} (π : A →+* F) (y₁ : Fin m → A) (t : A)
    (w : Fin m → F) (q : MvPolynomial (Fin m) A) :
    eval₂ π w (aeval (fun l => C (y₁ l) + C t * X l : Fin m → MvPolynomial (Fin m) A) q)
      = eval₂ π (fun l => π (y₁ l) + π t * w l) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, eval₂_mul, hp, aeval_X, eval₂_add, eval₂_C, eval₂_X]

theorem exists_aeval_affineSubst_eq_C_add_C_mul {A : Type u} [CommRing A] {m : ℕ} (y₁ : Fin m → A) (t : A)
    (q : MvPolynomial (Fin m) A) : ∃ r : MvPolynomial (Fin m) A,
    aeval (fun l => C (y₁ l) + C t * X l : Fin m → MvPolynomial (Fin m) A) q
      = C (aeval y₁ q) + C t * r := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp only [map_add, ha, hb]; ring⟩
  | mul_X p k hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨a * C (y₁ k) + (C (aeval y₁ p) + C t * a) * X k, ?_⟩
    simp only [map_mul, ha, aeval_X]; ring

theorem isHenselSolution_of_adjugate_mul_eq_C_mul {A : Type u} [CommRing A] {I : Ideal A} (p : HenselSystem A I) (π : A →+* F) (hπ : IsAdmissiblePoint I π)
    (y₁ : Fin p.m → A) (c t : A) (hc : IsUnit c) (ht : t ∈ I) (h1 : ∀ i, y₁ i - p.y₀ i ∈ I)
    (hd : (jacobian p.G y₁).det - c ∈ I) (H : Fin p.m → MvPolynomial (Fin p.m) A)
    (hH : ∀ i, ∑ j, C ((jacobian p.G y₁).adjugate i j) *
      aeval (fun l => C (y₁ l) + C t * X l : Fin p.m → MvPolynomial (Fin p.m) A) (p.G j) = C t * H i)
    (w : Fin p.m → F) (hw : ∀ i, ‖w i‖ ≤ 1) (h0 : ∀ i, eval₂ π w (H i) = 0) :
    p.IsHenselSolution π fun l => π (y₁ l) + π t * w l := by
  constructor
  · set M := π.mapMatrix (jacobian p.G y₁) with hM
    have hdet : M.det ≠ 0 := by
      rw [hM, ← RingHom.map_det]
      intro h
      have h2 := hπ.2 _ hd
      rw [map_sub, h, zero_sub, norm_neg] at h2
      obtain ⟨u, hu⟩ := hc.exists_left_inv
      have h3 := mul_lt_one_of_nonneg_of_lt_one_right (hπ.1 u) (norm_nonneg _) h2
      rw [← norm_mul, ← map_mul, hu] at h3
      simp at h3
    let g : Fin p.m → F := fun j => eval₂ π (fun l => π (y₁ l) + π t * w l) (p.G j)
    have hg : M.adjugate.mulVec g = 0 := by
      funext i
      have := congrArg (eval₂ π w) (hH i)
      rw [eval₂_mul, h0, mul_zero, eval₂_sum] at this
      simp only [eval₂_mul, eval₂_C, eval₂_aeval_affineSubst] at this
      rw [hM, ← RingHom.map_adjugate]
      exact this
    have := congrArg M.mulVec hg
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact fun i => congrFun ((smul_eq_zero.1 this).resolve_left hdet) i
  · intro i
    have : π (y₁ i) + π t * w i - π (p.y₀ i) = π (y₁ i - p.y₀ i) + π t * w i := by
      rw [map_sub]; ring
    simp only [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ.2 _ (h1 i)) ?_)
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hπ.2 _ ht) (hw i)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSolutions
