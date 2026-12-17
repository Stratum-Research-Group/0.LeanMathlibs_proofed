import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.HeightValuation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open Polynomial

structure PointData (κ M : Type u) [Field κ] [NormedField M] where
  i : κ →+* M
  triv : ∀ c, c ≠ 0 → ‖i c‖ = 1
  res : ∀ y : M, ‖y‖ ≤ 1 → ∃ c, ‖y - i c‖ < 1
  vals : ∀ r : ℝ, 0 < r → ∃ y : M, ‖y‖ = r
  s : M
  s_norm : ‖s‖ = Real.exp (-1)
  s_tr : ∀ f : Polynomial κ, f ≠ 0 → f.eval₂ i s ≠ 0

theorem exists_small_root {κ S : Type u} [Field κ] [IsAlgClosed κ] [NormedField S] (i : κ →+* S)
    (hi : ∀ c, c ≠ 0 → ‖i c‖ = 1) (y : S) :
    ∀ (n : ℕ) (R : κ[X]), R.natDegree = n → R ≠ 0 → ‖R.eval₂ i y‖ < 1 → ∃ r, ‖y - i r‖ < 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hn hR h
  by_cases h0 : R.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at h
    have hc : R.coeff 0 ≠ 0 := by
      intro hc; apply hR; rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    rw [hi _ hc] at h; exact absurd h (lt_irrefl 1)
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root R (by
      rw [Polynomial.degree_eq_natDegree hR]; exact_mod_cast h0)
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    set R₁ := R /ₘ (X - C r)
    have hR₁ : R₁ ≠ 0 := by intro h1; rw [h1, mul_zero] at hfac; exact hR hfac.symm
    have hdeg : R₁.natDegree < n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), Polynomial.natDegree_X_sub_C, ← hn]; omega
    rw [← hfac, Polynomial.eval₂_mul, norm_mul] at h
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    by_cases h1 : ‖y - i r‖ < 1
    · exact ⟨r, h1⟩
    · push Not at h1
      have : ‖R₁.eval₂ i y‖ < 1 := by
        by_contra h2; push Not at h2
        have := mul_le_mul h1 h2 zero_le_one (norm_nonneg _)
        linarith
      exact ih _ hdeg R₁ rfl hR₁ this

theorem norm_sum_lt_one {S : Type u} [NormedField S] [IsUltrametricDist S] {ι : Type*} (s : Finset ι)
    (g : ι → S) (h : ∀ k ∈ s, ‖g k‖ < 1) : ‖∑ k ∈ s, g k‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a (by simp)) ?_)
    exact ih fun k hk => h k (by simp [hk])

variable {κ : Type u} [Field κ] [IsAlgClosed κ]

theorem residue_algebraMap {S : Type u} [NormedField S] [IsUltrametricDist S] (f : initialBound κ →+* S)
    (hf : ∀ x, ‖f x‖ = ‖x‖) (y : S) (P : (initialBound κ)[X]) (hP : P ≠ 0) (hy0 : P.eval₂ f y = 0)
    (hy : ‖y‖ ≤ 1) : ∃ c, ‖y - f (normConstant c)‖ < 1 := by
  rcases hy.lt_or_eq with hy | hy
  · exact ⟨0, by simpa using hy⟩
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image P.support (fun k => ‖P.coeff k‖)
    (Polynomial.support_nonempty.mpr hP)
  set a := P.coeff k0
  have ha : a ≠ 0 := Polynomial.mem_support_iff.mp hk0
  set q : ℕ → initialBound κ := fun k => P.coeff k / a
  have hq : ∀ k, ‖q k‖ ≤ 1 := by
    intro k
    simp only [q, norm_div]
    by_cases hk : k ∈ P.support
    · exact div_le_one_of_le₀ (hmax k hk) (norm_nonneg _)
    · rw [Polynomial.notMem_support_iff.mp hk, norm_zero, zero_div]; exact zero_le_one
  set c : ℕ → κ := fun k => (q k).ofAbs.coeff 0
  have hc : ∀ k, ‖q k - normConstant (c k)‖ < 1 := fun k => residue_norm (q k) (hq k)
  have hck0 : c k0 ≠ 0 := by
    intro h0
    have := hc k0
    rw [h0, map_zero, sub_zero] at this
    have h1 : q k0 = 1 := div_self ha
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  set R : κ[X] := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (c k)
  have hRk0 : R.coeff k0 = c k0 := by
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_eq_single k0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exfalso; apply h
      simp only [Finset.mem_range]
      have := Polynomial.le_natDegree_of_mem_supp k0 hk0; omega
  have hR : R ≠ 0 := fun h => hck0 (by rw [← hRk0, h, Polynomial.coeff_zero])
  have hsum0 : ∑ k ∈ Finset.range (P.natDegree + 1), f (q k) * y ^ k = 0 := by
    have h1 : f a⁻¹ * P.eval₂ f y = 0 := by rw [hy0, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [q, div_eq_mul_inv, map_mul]; ring
  have hReval : R.eval₂ (f.comp normConstant) y =
      ∑ k ∈ Finset.range (P.natDegree + 1), (f (normConstant (c k)) - f (q k)) * y ^ k := by
    simp only [sub_mul, Finset.sum_sub_distrib, hsum0, sub_zero, R, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_monomial, RingHom.comp_apply]
  have hlt : ‖R.eval₂ (f.comp normConstant) y‖ < 1 := by
    rw [hReval]
    refine norm_sum_lt_one _ _ fun k _ => ?_
    rw [norm_mul, norm_pow, hy, one_pow, mul_one, ← map_sub, hf, norm_sub_rev]
    exact hc k
  have hi : ∀ c : κ, c ≠ 0 → ‖(f.comp normConstant) c‖ = 1 := fun c hc => by
    rw [RingHom.comp_apply, hf, norm_coeffNorm hc]
  obtain ⟨r, hr⟩ := exists_small_root (f.comp normConstant) hi y _ R rfl hR hlt
  exact ⟨r, hr⟩

theorem exists_point (hA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ambientAlgebraicClosure.{u}) (κ : Type u) [Field κ] [IsAlgClosed κ] :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M) (_ : IsAlgClosed M),
      Nonempty (PointData κ M) := by
  obtain ⟨S, _, _, _, _, f, hf⟩ := hA (initialBound κ)
  let _ : Algebra (initialBound κ) S := f.toAlgebra
  let M := algebraicClosure (initialBound κ) S
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed (initialBound κ)
  refine ⟨M, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  have hnorm : ∀ y : M, ‖y‖ = ‖(y : S)‖ := fun _ => rfl
  have hmap : ∀ x : initialBound κ, ((algebraMap (initialBound κ) M x : M) : S) = f x := fun _ => rfl
  exact {
    i := (algebraMap (initialBound κ) M).comp normConstant
    triv := fun c hc => by rw [RingHom.comp_apply, hnorm, hmap, hf, norm_coeffNorm hc]
    res := fun y hy => by
      have hal : IsAlgebraic (initialBound κ) (y : S) := mem_algebraicClosure_iff.mp y.2
      obtain ⟨P, hP, hP0⟩ := hal
      obtain ⟨c, hc⟩ := residue_algebraMap f hf (y : S) P hP (by rwa [Polynomial.aeval_def] at hP0)
        (by rwa [hnorm] at hy)
      exact ⟨c, by rw [hnorm]; exact hc⟩
    vals := fun r hr => ⟨algebraMap (initialBound κ) M (truncationIndex (-Real.log r)), by
      rw [hnorm, hmap, hf, norm_traceNorm, neg_neg, Real.exp_log hr]⟩
    s := algebraMap (initialBound κ) M (truncationIndex 1)
    s_norm := by rw [hnorm, hmap, hf, norm_traceNorm]
    s_tr := fun g hg => by
      rw [← Polynomial.hom_eval₂]
      exact (_root_.map_ne_zero _).mpr (traceNorm_eq_trace g hg) }

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
