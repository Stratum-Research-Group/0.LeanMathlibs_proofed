import Desingularization.SemistableReduction.ChartsOfValuations.RegularParametersHeight

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.Charts.RegularChartDimension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coe_aeval_mk {κ : Type} (R : Subalgebra k Ω) (zw : κ → Ω) (hzw : ∀ i, zw i ∈ R)
    (F : MvPolynomial κ k) :
    ((MvPolynomial.aeval (fun i => (⟨zw i, hzw i⟩ : R)) F : R) : Ω) = MvPolynomial.aeval zw F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem isIntegral_mvPolynomial_of_mem_adjoin {κ : Type} (R : Subalgebra k Ω) (zw : κ → Ω) (hzw : ∀ i, zw i ∈ R)
    [Algebra (MvPolynomial κ k) R]
    (hal : ∀ F, algebraMap (MvPolynomial κ k) R F = MvPolynomial.aeval (fun i => (⟨zw i, hzw i⟩ : R)) F)
    (θ : Ω) (hθ : θ ∈ R) (G : (MvPolynomial κ k)[X]) (hG : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval zw).toRingHom).eval θ = 0) :
    ∀ x ∈ Algebra.adjoin k (insert θ (Set.range zw)), ∀ hx : x ∈ R,
      IsIntegral (MvPolynomial κ k) (⟨x, hx⟩ : R) := by
  have hcomp : (R.val.toRingHom : R →+* Ω).comp (algebraMap (MvPolynomial κ k) R) =
      (MvPolynomial.aeval (R := k) zw).toRingHom := by
    apply RingHom.ext
    intro F
    rw [RingHom.comp_apply, hal]
    exact coe_aeval_mk R zw hzw F
  have key : ∀ x ∈ Algebra.adjoin k (insert θ (Set.range zw)), ∃ hx : x ∈ R,
      IsIntegral (MvPolynomial κ k) (⟨x, hx⟩ : R) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · refine ⟨hθ, G, hG, Subtype.ext ?_⟩
        have := Polynomial.hom_eval₂ G (algebraMap (MvPolynomial κ k) R) R.val.toRingHom ⟨x, hθ⟩
        rw [hcomp] at this
        change R.val.toRingHom _ = _
        rw [this]
        rw [← Polynomial.eval_map]
        simpa using hroot
      · refine ⟨hzw i, ?_⟩
        have : (⟨zw i, hzw i⟩ : R) = algebraMap (MvPolynomial κ k) R (MvPolynomial.X i) := by
          rw [hal]; simp
        rw [this]
        exact isIntegral_algebraMap
    | algebraMap r =>
      refine ⟨R.algebraMap_mem r, ?_⟩
      have : (⟨algebraMap k Ω r, R.algebraMap_mem r⟩ : R) =
          algebraMap (MvPolynomial κ k) R (MvPolynomial.C r) := by
        rw [hal]; apply Subtype.ext; rw [coe_aeval_mk]; simp
      rw [this]
      exact isIntegral_algebraMap
    | add x y _ _ hx hy =>
      obtain ⟨hx, ix⟩ := hx
      obtain ⟨hy, iy⟩ := hy
      exact ⟨R.add_mem hx hy, ix.add iy⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx, ix⟩ := hx
      obtain ⟨hy, iy⟩ := hy
      exact ⟨R.mul_mem hx hy, ix.mul iy⟩
  intro x hx hR
  obtain ⟨_, h⟩ := key x hx
  exact h

theorem comap_lt_comap_of_isIntegral {R D : Subalgebra k Ω} (hRD : R = localizationAtCenterSubalgebra w D) {P : Type*} [CommRing P] [Algebra P R]
    (hint : ∀ x ∈ D, ∀ hx : x ∈ R, IsIntegral P (⟨x, hx⟩ : R))
    (p p' : Ideal R) [p.IsPrime] (hlt : p < p') :
    p.comap (algebraMap P R) < p'.comap (algebraMap P R) := by
  obtain ⟨f, hf', hf⟩ := SetLike.exists_of_lt hlt
  have hfc : (f : Ω) ∈ localizationAtCenterSubalgebra w D := hRD ▸ f.2
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hfc
  have hDR : D ≤ R := hRD ▸ le_localizationAtCenterSubalgebra D
  have h0 : h ≠ 0 := by intro h'; rw [h', map_zero] at hh1; exact zero_ne_one hh1
  let gR : R := ⟨g, hDR hg⟩
  let hR : R := ⟨h, hDR hh⟩
  have hge : gR = f * hR := Subtype.ext (by
    change g = (f : Ω) * h
    rw [hfe, div_mul_cancel₀ _ h0])
  have hu : IsUnit hR := by
    refine isUnit_iff_exists_inv.2 ⟨⟨h⁻¹, ?_⟩, Subtype.ext ?_⟩
    · rw [hRD]; exact inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra D hh) hh1
    · exact mul_inv_cancel₀ h0
  refine Ideal.comap_lt_comap_of_integral_mem_sdiff hlt.le ⟨?_, ?_⟩ (hint g hg (hDR hg))
  · change gR ∈ p'
    rw [hge]; exact p'.mul_mem_right _ hf'
  · intro hgp
    change gR ∈ p at hgp
    rw [hge] at hgp
    rcases Ideal.IsPrime.mem_or_mem ‹_› hgp with h1 | h1
    · exact hf h1
    · exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h1 hu)

end Desingularization.SemistableReduction.Charts.RegularChartDimension
