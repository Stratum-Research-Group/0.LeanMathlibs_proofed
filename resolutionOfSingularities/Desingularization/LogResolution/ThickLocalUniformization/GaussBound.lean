import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ThickLocalUniformization.UltrametricBoundFamily
import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfActionDefs
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionValues
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.ThickLocalUniformization.SimpleZeroTruncation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

theorem exists_isPresentedFunctionWithResidue_eq_eval_at_zero {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I : Ideal A) (F : Type u) [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (E : α → MvPolynomial (α ⊕ ρ) A) (hCoeffMem : ∀ j d, coeff d (E j) ∈ I) (z : MvPolynomial (α ⊕ ρ) A) (a₀ : A)
    (hz : ∀ d, coeff d (z - C a₀) ∈ I) :
    ∃ g : (A →+* F) → F, IsPresentedFunctionWithResidue κ I g a₀ ∧ ∀ π, IsAdmissible I π → ∀ Y : α → F, (∀ j, ‖Y j‖ < 1) →
      (∀ j, Y j + eval₂ π (Sum.elim Y (seriesValue n arg φ π Y)) (E j) = 0) →
      g π = eval₂ π (Sum.elim Y (seriesValue n arg φ π Y)) z := by
  classical
  let G : α → MvPolynomial (α ⊕ ρ) A := fun j => X (Sum.inl j) + E j
  have hdI : ∀ j x d, coeff d (pderiv x (E j)) ∈ I := fun j x d => by
    rw [coeff_pderiv]; exact Ideal.mul_mem_right _ _ (hCoeffMem j _)
  obtain ⟨P, e, f, h1, h2, h3, h4⟩ := exists_implicitPresentation (F := F) (I := I) n arg φ G (fun _ => 0)
    (fun l i => I.zero_mem)
    (fun j => by
      simp only [G, map_add, aeval_X, Sum.elim_inl, zero_add]
      exact aeval_mem_of_forall_coeff_mem _ _ _ (hCoeffMem j))
    ⟨1, by
      rw [one_mul, ← Ideal.Quotient.eq, RingHom.map_det, map_one]
      have : (Ideal.Quotient.mk I).mapMatrix (jacobian n arg φ G fun _ => 0) = 1 := by
        ext j a
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobian, Matrix.of_apply, G, map_add, map_sum, map_mul]
        have z1 : ∀ x, Ideal.Quotient.mk I (aeval (Sum.elim (fun _ : α => (0 : A)) fun l => algebraMap κ A (φ l 0))
            (pderiv x (E j))) = 0 := fun x => Ideal.Quotient.eq_zero_iff_mem.2 (aeval_mem_of_forall_coeff_mem _ _ _ (hdI j x))
        simp only [z1, pderiv_X, add_zero]
        by_cases hja : j = a
        · subst hja; simp
        · simp [hja, Matrix.one_apply, Pi.single_apply]
      rw [this, Matrix.det_one]⟩
  let zp : MvPolynomial (Fin P.m ⊕ Fin P.r) A := rename (Sum.map e f) z
  let g : (A →+* F) → F := fun π =>
    if h : ∃ y, P.IsSolutionAt π y then eval₂ π (Sum.elim h.choose (P.seriesValue π h.choose)) zp else 0
  have hF : ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y → g π = eval₂ π (Sum.elim y (P.seriesValue π y)) zp := by
    intro π hπ y hy
    have hex : ∃ y, P.IsSolutionAt π y := ⟨y, hy⟩
    have : hex.choose = y := (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ).unique hex.choose_spec hy
    simp only [g, dif_pos hex, this]
  refine ⟨g, ⟨P, zp, ?_, hF⟩, fun π hπ Y hY hz0 => ?_⟩
  · have := aeval_mem_of_forall_coeff_mem I ((Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) ∘ Sum.map e f) _ hz
    simpa [zp, aeval_rename] using this
  · have he : (Y ∘ e.symm) ∘ e = Y := by funext a; simp
    have hsolY : P.IsSolutionAt π (Y ∘ e.symm) := by
      rw [h4, he]
      exact ⟨fun j => by simpa [G] using hz0 j, fun a => by simpa using hY a⟩
    rw [hF π hπ _ hsolY, eval₂_rename]
    congr 1
    funext x
    rcases x with a | l
    · simp
    · simp [h3, he]

theorem eq_tsum_taylorMap_of_norm_sub_le {κ : Type u} [Field κ] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] (π χ : κ →+* F) (hπ : ∀ c, ‖π c‖ ≤ 1) (ρ : ℝ) (hρ : ρ < 1)
    (h : ∀ c, ‖χ c - π c‖ ≤ ρ) (c : κ) :
    χ c = ∑' d : Fin e →₀ ℕ, π (t.T c d) * ∏ i, (χ (t.s i) - π (t.s i)) ^ d i := by
  set σ : Fin e → F := fun b => χ (t.s b) - π (t.s b)
  have hσ : ∀ b, ‖σ b‖ < 1 := fun b => (h _).trans_lt hρ
  have hr0 : 0 ≤ ρ := (norm_nonneg _).trans (h 0)
  obtain ⟨χ0, -, hu⟩ := twistExistsUnique t F π σ hπ hσ
  have hc : IsTwist t π σ (TaylorHom.taylorHom t π σ hπ ρ hr0 hρ fun b => h _) :=
    ⟨fun b => TaylorHom.taylorHom_pBasis t _ σ hπ ρ hr0 hρ _ b, ρ, hρ, TaylorHom.norm_taylorHom_sub_le t _ σ hπ ρ hr0 hρ _⟩
  have e1 : χ = TaylorHom.taylorHom t π σ hπ ρ hr0 hρ fun b => h _ :=
    (hu χ ⟨fun b => by simp [σ], ρ, hρ, h⟩).trans (hu _ hc).symm
  exact (congrArg (fun f : κ →+* F => f c) e1).trans (TaylorHom.taylorHom_apply t π σ hπ ρ hr0 hρ _ c)

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ}

def gaussBound (e : ℕ) : ℝ≥0 → MvPolynomial (Fin e) K → Prop := coeffBound (fun r x => v x ≤ r) (Fin e)

theorem isUltrametricBoundFamily_gaussBound : IsUltrametricBoundFamily (gaussBound v e) := (isUltrametricBoundFamily_valuation_le v).coeffBound _

theorem norm_eval₂_le_of_coeffBound {R : Type*} [CommRing R] {N : ℝ≥0 → R → Prop} {τ : Type*} (π : R →+* F)
    (hπ : ∀ r x, N r x → ‖π x‖ ≤ r) (y : τ → F) (hy : ∀ i, ‖y i‖ ≤ 1) {r : ℝ≥0} {Q : MvPolynomial τ R}
    (h : coeffBound N τ r Q) : ‖eval₂ π y Q‖ ≤ r := by
  rw [eval₂_eq]
  refine norm_sum_le_of_forall_norm_le _ _ r.2 fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)).trans
    (hπ _ _ (h d))
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy i)

variable {v}
theorem norm_eval₂Hom_le_of_gaussBound {P : K →+* F} {s : Fin e → F} (h : IsIsometricPolydiscPoint v P s) (r : ℝ≥0) (x : MvPolynomial (Fin e) K) (hx : gaussBound v e r x) :
    ‖eval₂Hom P s x‖ ≤ r :=
  norm_eval₂_le_of_coeffBound P (N := fun r x => v x ≤ r) (fun r x hx => by rw [h.1]; exact_mod_cast hx) s h.2 hx

omit [IsUltrametricDist F] in
theorem gaussBound_of_norm_eval₂Hom_le {P : K →+* F} {s : Fin e → F} (h : IsIsometricPolydiscPoint v P s)
    (hG : ∀ (q : MvPolynomial (Fin e) K) d, ‖P (q.coeff d)‖ ≤ ‖eval₂ P s q‖) {r : ℝ≥0} {x : MvPolynomial (Fin e) K}
    (hx : ‖eval₂Hom P s x‖ ≤ r) : gaussBound v e r x := fun d => by
  have := (hG x d).trans hx
  rw [h.1] at this; exact_mod_cast this

theorem exists_gaussBound (x : MvPolynomial (Fin e) K) : ∃ r, gaussBound v e r x :=
  ⟨x.support.sup fun d => v (coeff d x), fun d => by
    by_cases hd : d ∈ x.support
    · exact Finset.le_sup (f := fun d => v (coeff d x)) hd
    · rw [notMem_support_iff.1 hd]; simp⟩

theorem exists_integer_lift_mem_smallConstantsIdeal {r : ℝ≥0} (hr : r < 1) (x : MvPolynomial (Fin e) K) (hx : gaussBound v e r x) :
    ∃ y : MvPolynomial (Fin e) v.integer, map v.integer.subtype y = x ∧ y ∈ smallConstantsIdeal v e := by
  refine ⟨∑ d ∈ x.support, monomial d ⟨coeff d x, (hx d).trans hr.le⟩, ?_, Ideal.sum_mem _ fun d _ => ?_⟩
  · rw [map_sum]; simp only [map_monomial]; exact x.as_sum.symm
  · have key : ∀ a : v.integer, v (a : K) < 1 → monomial d a ∈ smallConstantsIdeal v e := fun a ha => by
      rw [← mul_one a, ← C_mul_monomial]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)
    exact key _ ((hx d).trans_lt hr)

theorem exists_integer_coeff_lift_mem_smallConstantsIdeal {τ : Type*} {r : ℝ≥0} (hr : r < 1) (Q : MvPolynomial τ (MvPolynomial (Fin e) K))
    (hQ : coeffBound (gaussBound v e) τ r Q) : ∃ Q' : MvPolynomial τ (MvPolynomial (Fin e) v.integer),
      map (map v.integer.subtype) Q' = Q ∧ ∀ d, coeff d Q' ∈ smallConstantsIdeal v e := by
  classical
  choose y hy hm using fun d => exists_integer_lift_mem_smallConstantsIdeal hr _ (hQ d)
  refine ⟨∑ d ∈ Q.support, monomial d (y d), ?_, fun d => ?_⟩
  · rw [map_sum]; simp only [map_monomial, hy]; exact Q.as_sum.symm
  · rw [coeff_sum]
    refine Ideal.sum_mem _ fun d' _ => ?_
    rw [coeff_monomial]; split_ifs
    · exact hm _
    · exact Ideal.zero_mem _

omit [IsUltrametricDist F] in
theorem eval₂Hom_comp_map (P : K →+* F) (s : Fin e → F) :
    (eval₂Hom P s).comp (map v.integer.subtype) = eval₂Hom (P.comp v.integer.subtype) s := by
  ext x <;> simp

theorem isAdmissible_smallConstantsIdeal_eval₂Hom {P : K →+* F} {s : Fin e → F} (h : IsIsometricPolydiscPoint v P s) :
    IsAdmissible (smallConstantsIdeal v e) (eval₂Hom (P.comp v.integer.subtype) s) := by
  have h1 : ∀ a, ‖eval₂Hom (P.comp v.integer.subtype) s a‖ ≤ 1 := fun a => by
    rw [← eval₂Hom_comp_map]
    exact norm_eval₂Hom_le_of_gaussBound h 1 _ fun d => by rw [coeff_map]; exact (coeff d a).2
  refine ⟨h1, fun a ha => ?_⟩
  refine Submodule.span_induction (p := fun x _ => ‖eval₂Hom (P.comp v.integer.subtype) s x‖ < 1) ?_ (by simp)
    (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ha
  · rintro _ ⟨r, hr, rfl⟩
    simp only [coe_eval₂Hom, eval₂_C, RingHom.comp_apply, Subring.coe_subtype, h.1]
    exact_mod_cast hr
  · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 r)) hx
end

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
