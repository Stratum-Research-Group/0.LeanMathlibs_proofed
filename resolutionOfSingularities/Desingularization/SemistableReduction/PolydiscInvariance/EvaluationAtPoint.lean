import Desingularization.SemistableReduction.PolydiscInvariance.GaussValuationFractionField
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ}

noncomputable def toImageField (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (hL : IsImageField P L) : K →+* L where
  toFun f := ⟨P f, (hL _).2 ⟨f, rfl⟩⟩
  map_one' := Subtype.ext (map_one P)
  map_mul' x y := Subtype.ext (map_mul P x y)
  map_zero' := Subtype.ext (map_zero P)
  map_add' x y := Subtype.ext (map_add P x y)

theorem norm_map_coeff_le_norm_eval₂ (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (hL : IsImageField P L) (a : Fin N → Ω)
    (ha : IsGaussTuple (normValuation Ω) L.val a 1) (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) :
    ‖P (p.coeff d)‖ ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) a p‖ := by
  have h := ha.2 (MvPolynomial.map (toImageField P L hL) p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hc : ((L.val : L →+* Ω).comp (toImageField P L hL)) = (P : K →+* Ω) := by ext f; rfl
  rw [hc] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  exact_mod_cast h

theorem nnnorm_eval₂_le_of_nnnorm_map_coeff_le (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
    (ha : IsGaussTuple (normValuation Ω) L.val a 1) (p : MvPolynomial (Fin N) K) (t : ℝ≥0)
    (ht : ∀ d, ‖P (p.coeff d)‖₊ ≤ t) : ‖MvPolynomial.eval₂ (P : K →+* Ω) a p‖₊ ≤ t := by
  rw [MvPolynomial.eval₂_eq']
  have := (normValuation Ω).map_sum_le (s := p.support)
    (f := fun d => (P : K →+* Ω) (p.coeff d) * ∏ i, a i ^ d i) (g := t) (fun d _ => by
      rw [map_mul, map_prod]
      simp only [map_pow, ha.1, Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
      exact ht d)
  exact this

noncomputable def evalAt (P : K →ₐ[k] Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) K →ₐ[k] Ω :=
  { MvPolynomial.eval₂Hom (P : K →+* Ω) a with
    commutes' := fun c => by simp [MvPolynomial.algebraMap_apply] }

theorem evalAt_apply (P : K →ₐ[k] Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) K) :
    evalAt P a p = MvPolynomial.eval₂ (P : K →+* Ω) a p := rfl

theorem gaussNorm_coe_eq_norm_evalAt {P : K →ₐ[k] Ω} (hP : ∀ f, ‖P f‖ = η.v f) (L : IntermediateField k Ω) (hL : IsImageField P L)
    {a : Fin N → Ω} (ha : IsGaussTuple (normValuation Ω) L.val a 1) (p : MvPolynomial (Fin N) K) :
    gaussNorm η (p : MvPowerSeries (Fin N) K) = ‖evalAt P a p‖ := by
  have hb : ∀ d, η.v (coeff d (p : MvPowerSeries (Fin N) K)) ≤ ‖evalAt P a p‖ := fun d => by
    rw [MvPolynomial.coeff_coe, ← hP]; exact norm_map_coeff_le_norm_eval₂ P L hL a ha p d
  refine le_antisymm (gaussNorm_le hb) ?_
  have h := nnnorm_eval₂_le_of_nnnorm_map_coeff_le P L a ha p (gaussNorm η (p : MvPowerSeries (Fin N) K)).toNNReal (fun d => by
    rw [Real.le_toNNReal_iff_coe_le (gaussNorm_nonneg _), coe_nnnorm, hP, ← MvPolynomial.coeff_coe]
    exact toFun_coeff_le_gaussNorm ⟨_, hb⟩ d)
  rw [Real.le_toNNReal_iff_coe_le (gaussNorm_nonneg _), coe_nnnorm] at h
  exact h

theorem trdeg_polynomialFractionField_finite [Algebra.EssFiniteType k K] (σ : Type) [Finite σ] :
    Algebra.trdeg k (PolynomialFractionField K σ) < Cardinal.aleph0 := by
  have : FinTrdeg k (PolynomialFractionField K σ) := FinTrdeg.trans k K (PolynomialFractionField K σ)
  exact trdeg_lt_aleph0 k _

end Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
