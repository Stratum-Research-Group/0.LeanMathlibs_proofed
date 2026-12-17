import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussValuationFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {η : SeminormPoint vk K} {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ}

noncomputable def toImageField (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (hL : IsImageField P L) : K →+* L where
  toFun f := ⟨P f, (hL _).2 ⟨f, rfl⟩⟩
  map_one' := Subtype.ext (map_one P)
  map_mul' x y := Subtype.ext (map_mul P x y)
  map_zero' := Subtype.ext (map_zero P)
  map_add' x y := Subtype.ext (map_add P x y)

theorem norm_apply_coeff_le_norm_eval₂ (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (hL : IsImageField P L) (a : Fin N → Ω)
    (ha : IsGaussTuple (normValuation Ω) L.val a 1) (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) :
    ‖P (p.coeff d)‖ ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) a p‖ := by
  have h := ha.2 (MvPolynomial.map (toImageField P L hL) p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hc : ((L.val : L →+* Ω).comp (toImageField P L hL)) = (P : K →+* Ω) := by ext f; rfl
  rw [hc] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  exact_mod_cast h

theorem nnnorm_eval₂_le_of_forall_coeff (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω)
    (ha : IsGaussTuple (normValuation Ω) L.val a 1) (p : MvPolynomial (Fin N) K) (t : ℝ≥0)
    (ht : ∀ d, ‖P (p.coeff d)‖₊ ≤ t) : ‖MvPolynomial.eval₂ (P : K →+* Ω) a p‖₊ ≤ t := by
  rw [MvPolynomial.eval₂_eq']
  have := (normValuation Ω).map_sum_le (s := p.support)
    (f := fun d => (P : K →+* Ω) (p.coeff d) * ∏ i, a i ^ d i) (g := t) (fun d _ => by
      rw [map_mul, map_prod]
      simp only [map_pow, ha.1, Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
      exact ht d)
  exact this

noncomputable def evalAlgHom (P : K →ₐ[k] Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) K →ₐ[k] Ω :=
  { MvPolynomial.eval₂Hom (P : K →+* Ω) a with
    commutes' := fun c => by simp [MvPolynomial.algebraMap_apply] }

theorem evalAlgHom_apply (P : K →ₐ[k] Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) K) :
    evalAlgHom P a p = MvPolynomial.eval₂ (P : K →+* Ω) a p := rfl

theorem gaussNorm_coe_eq_norm_evalAlgHom {P : K →ₐ[k] Ω} (hP : ∀ f, ‖P f‖ = η.v f) (L : IntermediateField k Ω) (hL : IsImageField P L)
    {a : Fin N → Ω} (ha : IsGaussTuple (normValuation Ω) L.val a 1) (p : MvPolynomial (Fin N) K) :
    gaussNorm η (p : MvPowerSeries (Fin N) K) = ‖evalAlgHom P a p‖ := by
  have hb : ∀ d, η.v (coeff d (p : MvPowerSeries (Fin N) K)) ≤ ‖evalAlgHom P a p‖ := fun d => by
    rw [MvPolynomial.coeff_coe, ← hP]; exact norm_apply_coeff_le_norm_eval₂ P L hL a ha p d
  refine le_antisymm (gaussNorm_le hb) ?_
  have h := nnnorm_eval₂_le_of_forall_coeff P L a ha p (gaussNorm η (p : MvPowerSeries (Fin N) K)).toNNReal (fun d => by
    rw [Real.le_toNNReal_iff_coe_le (gaussNorm_nonneg _), coe_nnnorm, hP, ← MvPolynomial.coeff_coe]
    exact toFun_coeff_le_gaussNorm ⟨_, hb⟩ d)
  rw [Real.le_toNNReal_iff_coe_le (gaussNorm_nonneg _), coe_nnnorm] at h
  exact h

theorem trdeg_fractionFieldMvPolynomial_lt_alephZero [Algebra.EssFiniteType k K] (σ : Type) [Finite σ] :
    Algebra.trdeg k (FractionFieldMvPolynomial K σ) < Cardinal.aleph0 := by
  have : FinTrdeg k (FractionFieldMvPolynomial K σ) := FinTrdeg.trans k K (FractionFieldMvPolynomial K σ)
  exact trdeg_lt_aleph0 k _
