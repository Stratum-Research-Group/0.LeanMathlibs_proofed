import Desingularization.SemistableReduction.SameTranscendenceDegree.TermsDominatedByEval
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.DominatedTerms
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monomialChart_adjoin_isMonomial_eval (hT : Charts.ToricChartAdjoin k Ω w) (l K : IntermediateField k Ω) (S : MonomialChart w l) (U0 : Ω)
    (hK : l ⊔ k⟮U0⟯ = K) (hU1 : w U0 < 1) (hU0 : U0 ≠ 0) (htr : Transcendental l U0)
    (hRS : SameRatRankResTrdeg w l (l ⊔ k⟮U0⟯)) (φ : Polynomial Ω) (hφ : φ ≠ 0) (hdom : TermsDominatedByEval w U0 φ)
    (hmono : ∀ j, φ.coeff j ≠ 0 → S.IsMonomial (φ.coeff j)) :
    ∃ C' : MonomialChart w K, S.R ≤ C'.R ∧ (∀ i, C'.IsMonomial (S.x i)) ∧ C'.IsMonomial U0 ∧
      C'.IsMonomial (φ.eval U0) ∧ ∀ A, S.HasMonomialDenominatorsOver A → C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {U0}) := by
  classical
  subst hK
  have hdec : ∀ j, ∃ e : Ω, ∃ a : Fin S.r → ℤ,
      φ.coeff j ≠ 0 → e ∈ S.R ∧ w e = 1 ∧ φ.coeff j = e * laurentMonomial S.x a := by
    intro j
    by_cases hj : φ.coeff j = 0
    · exact ⟨0, 0, fun h => absurd hj h⟩
    · obtain ⟨e, he, he1, a, ha⟩ := hmono j hj
      exact ⟨e, a, fun _ => ⟨he, he1, ha⟩⟩
  choose e a he using hdec
  obtain ⟨j0, hj0, hmax⟩ := φ.support.exists_max_image (fun j => w (φ.coeff j) * w U0 ^ j)
    (Polynomial.support_nonempty.2 hφ)
  have hj0' : φ.coeff j0 ≠ 0 := Polynomial.mem_support_iff.1 hj0
  let u : Option (Fin S.r) → Ω := fun o => Option.elim o U0 S.x
  let b : ℕ → Option (Fin S.r) → ℤ := fun j o => Option.elim o ((j : ℤ) - j0) (fun i => a j i - a j0 i)
  let Λ := (φ.support.image b).filter (fun t => w (laurentMonomial u t) < 1)
  obtain ⟨C', ζ, h, n, -, hζ1, -, -, -, hR, hmon, hden⟩ :=
    hT l S U0 hU1 htr hRS Λ (fun t ht => (Finset.mem_filter.1 ht).2)
  have hζR : ζ ∈ C'.R := by
    rw [hR]
    exact le_centerSubalgebra w _ ((le_sup_right : Algebra.adjoin k _ ≤ S.R ⊔ _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hSR : S.R ≤ C'.R := fun f hf => by
    rw [hR]; exact le_centerSubalgebra w _ ((le_sup_left : S.R ≤ S.R ⊔ _) hf)
  have hζi : ζ⁻¹ ∈ C'.R := C'.inv_mem hζR hζ1
  have hmonoC : ∀ t, C'.IsMonomial (laurentMonomial u t) := by
    intro t
    obtain ⟨α, β, heq, -⟩ := hmon t
    rw [heq]
    exact (C'.isMonomial_laurentMonomial α).mul ((C'.isMonomial_of_valuation_eq_one hζR hζ1).zpow β)
  have hmemC : ∀ t, w (laurentMonomial u t) ≤ 1 → (w (laurentMonomial u t) < 1 → t ∈ Λ) → laurentMonomial u t ∈ C'.R := by
    intro t h1 hΛ
    obtain ⟨α, β, heq, hpos⟩ := hmon t
    rcases lt_or_eq_of_le h1 with hlt | heq1
    · rw [heq]
      exact mul_mem (laurentMonomial_mem _ _ (fun i => (C'.x_mem i).1) α fun j => (hpos (Or.inl (hΛ hlt)) j).le)
        (zpow_mem_of_inv_mem _ hζR hζi β)
    · have hα : α = 0 := by
        refine C'.valIndep.2 α ?_
        rw [← valuation_laurentMonomial]
        have := heq1
        rw [heq, map_mul, map_zpow₀, hζ1, one_zpow, mul_one] at this
        exact this
      rw [heq, hα, laurentMonomial_zero, one_mul]
      exact zpow_mem_of_inv_mem _ hζR hζi β
  have hU0M : C'.IsMonomial U0 := by
    have := hmonoC (Pi.single none 1)
    rwa [laurentMonomial_single] at this
  have hxM : ∀ i, C'.IsMonomial (S.x i) := by
    intro i
    have := hmonoC (Pi.single (some i) 1)
    rwa [laurentMonomial_single] at this
  refine ⟨C', hSR, hxM, hU0M, ?_, hden⟩
  have hDne : φ.coeff j0 * U0 ^ j0 ≠ 0 := mul_ne_zero hj0' (pow_ne_zero _ hU0)
  have hwD : 0 < w (φ.coeff j0 * U0 ^ j0) := (Valuation.pos_iff w).2 hDne
  have hej0 : e j0 ≠ 0 := fun h0 => by
    have := (he j0 hj0').2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hm0 : laurentMonomial S.x (a j0) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (S.monomialCoordinates_ne_zero i)
  have hratio : ∀ j ∈ φ.support,
      φ.coeff j * U0 ^ j = φ.coeff j0 * U0 ^ j0 * (e j / e j0 * laurentMonomial u (b j)) := by
    intro j hj
    have hj' := Polynomial.mem_support_iff.1 hj
    have hb : laurentMonomial u (b j) = U0 ^ ((j : ℤ) - j0) * laurentMonomial S.x (a j - a j0) := by
      rw [laurentMonomial_option_elim]; rfl
    rw [hb, laurentMonomial_sub _ S.monomialCoordinates_ne_zero, zpow_sub₀ hU0, zpow_natCast, zpow_natCast, (he j hj').2.2,
      (he j0 hj0').2.2]
    field_simp
  have hsum : φ.eval U0 = φ.coeff j0 * U0 ^ j0 * ∑ j ∈ φ.support, e j / e j0 * laurentMonomial u (b j) := by
    rw [eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl hratio
  have hterm_le : ∀ j ∈ φ.support, w (laurentMonomial u (b j)) ≤ 1 := by
    intro j hj
    have h1 : w (φ.coeff j * U0 ^ j) ≤ w (φ.coeff j0 * U0 ^ j0) := by
      simpa only [map_mul, map_pow] using hmax j hj
    rw [hratio j hj, Valuation.map_mul w (φ.coeff j0 * U0 ^ j0), Valuation.map_mul w (e j / e j0),
      map_div₀, (he j (Polynomial.mem_support_iff.1 hj)).2.1, (he j0 hj0').2.1, div_one, one_mul] at h1
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hwD
  have hQR : ∑ j ∈ φ.support, e j / e j0 * laurentMonomial u (b j) ∈ C'.R := by
    refine sum_mem fun j hj => mul_mem (hSR ?_) (hmemC _ (hterm_le j hj)
      (fun hlt => Finset.mem_filter.2 ⟨Finset.mem_image_of_mem b hj, hlt⟩))
    rw [div_eq_mul_inv]
    exact mul_mem (he j (Polynomial.mem_support_iff.1 hj)).1 (S.inv_mem (he j0 hj0').1 (he j0 hj0').2.1)
  have hQ1 : w (∑ j ∈ φ.support, e j / e j0 * laurentMonomial u (b j)) = 1 := by
    have hle := valuation_eval_le_of_forall_le w U0 φ j0 (fun j hj => hmax j hj)
    have hge := hdom j0
    have heq : w (φ.eval U0) = w (φ.coeff j0 * U0 ^ j0) := by
      rw [map_mul, map_pow]; exact le_antisymm hle hge
    rw [hsum, Valuation.map_mul w (φ.coeff j0 * U0 ^ j0)] at heq
    exact mul_left_cancel₀ hwD.ne' (heq.trans (mul_one _).symm)
  rw [hsum]
  exact (((hmono j0 hj0').of_localRing_le hSR hxM).mul (hU0M.pow j0)).mul (C'.isMonomial_of_valuation_eq_one hQR hQ1)

end Desingularization.SemistableReduction.GoodCharts.DominatedTerms
