import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.QuotientDistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {l : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.baseToSubalgebraHom (B : Subalgebra k K) (R : Subalgebra k K') (hB : ∀ β : B, algebraMap K K' (β : K) ∈ R) :
    B →+* R :=
  ((algebraMap K K').comp (algebraMap B K)).codRestrict R hB

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.varUnit {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (R : Subalgebra k K') (hvR : ∀ i, v i ∈ R)
    (hviR : ∀ i, (v i)⁻¹ ∈ R) (i : Fin l) : Rˣ :=
  ⟨⟨v i, hvR i⟩, ⟨(v i)⁻¹, hviR i⟩, Subtype.ext (mul_inv_cancel₀ (hv i)), Subtype.ext (inv_mul_cancel₀ (hv i))⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.laurentEvalSubalgebra (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (R : Subalgebra k K')
    (hB : ∀ β : B, algebraMap K K' (β : K) ∈ R) (hvR : ∀ i, v i ∈ R) (hviR : ∀ i, (v i)⁻¹ ∈ R) : LaurentRing B l →+* R :=
  laurentLift (baseToSubalgebraHom B R hB) (varUnit hv R hvR hviR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.coe_laurentEvalSubalgebra (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (R : Subalgebra k K')
    (hB : ∀ β : B, algebraMap K K' (β : K) ∈ R) (hvR : ∀ i, v i ∈ R) (hviR : ∀ i, (v i)⁻¹ ∈ R) (f : LaurentRing B l) :
    ((laurentEvalSubalgebra B hv R hB hvR hviR f : R) : K') = laurentEval B v hv f := by
  have h := comp_laurentLift (R.val : R →ₐ[k] K').toRingHom (baseToSubalgebraHom B R hB) (varUnit hv R hvR hviR)
  have e1 : (R.val : R →ₐ[k] K').toRingHom.comp (baseToSubalgebraHom B R hB) = (algebraMap K K').comp (algebraMap B K) :=
    RingHom.ext fun _ => rfl
  have e2 : (fun i => Units.map (R.val : R →ₐ[k] K').toRingHom.toMonoidHom (varUnit hv R hvR hviR i)) =
      fun i => Units.mk0 (v i) (hv i) := funext fun i => Units.ext rfl
  rw [e1, e2] at h
  exact congrArg (fun g : LaurentRing B l →+* K' => g f) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.map_laurentEvalSubalgebra {F : Type u} [CommRing F] (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
    (R : Subalgebra k K') (hB : ∀ β : B, algebraMap K K' (β : K) ∈ R) (hvR : ∀ i, v i ∈ R)
    (hviR : ∀ i, (v i)⁻¹ ∈ R) (η : R →+* F) (f : LaurentRing B l) :
    η (laurentEvalSubalgebra B hv R hB hvR hviR f) =
      laurentLift (η.comp (baseToSubalgebraHom B R hB)) (fun i => Units.map η.toMonoidHom (varUnit hv R hvR hviR i)) f := by
  rw [← RingHom.comp_apply, laurentEvalSubalgebra, comp_laurentLift]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.untiltFieldNorm_one (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) : untiltFieldNorm V ξ 1 = 1 :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_one hC (ChartDistanceProperties.untiltNormIsValuation V) hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.untiltFieldNorm_sub_comm (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (a b : UntiltField V ξ) : untiltFieldNorm V ξ (a - b) = untiltFieldNorm V ξ (b - a) := by
  rw [← neg_sub, LaurentExpansion.untiltFieldNorm_neg hC (ChartDistanceProperties.untiltNormIsValuation V) hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.untiltFieldNorm_eq_one_of_sub_one_le (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {δ : ℝ≥0} (hδ : δ < 1) {z : UntiltField V ξ}
    (hz : untiltFieldNorm V ξ (z - 1) ≤ δ) : untiltFieldNorm V ξ z = 1 := by
  have h1 := LaurentExpansion.norm_add_le_max hC hξ (z - 1) 1
  rw [sub_add_cancel, untiltFieldNorm_one hC hξ] at h1
  have h2 := LaurentExpansion.norm_add_le_max hC hξ z (-(z - 1))
  have e : z + -(z - 1) = 1 := by ring
  rw [e, untiltFieldNorm_one hC hξ, LaurentExpansion.untiltFieldNorm_neg hC (ChartDistanceProperties.untiltNormIsValuation V) hξ] at h2
  refine le_antisymm (h1.trans (max_le (hz.trans hδ.le) le_rfl)) ?_
  by_contra hlt
  push_neg at hlt
  rcases le_max_iff.1 h2 with h | h
  · exact absurd h (not_le.2 hlt)
  · exact absurd (h.trans hz) (not_le.2 hδ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.unitsNearOneSubgroup (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {δ : ℝ≥0} (hδ : δ < 1) : Subgroup (UntiltField V ξ)ˣ where
  carrier := {z | untiltFieldNorm V ξ ((z : UntiltField V ξ) - 1) ≤ δ}
  one_mem' := by
    show untiltFieldNorm V ξ ((1 : UntiltField V ξ) - 1) ≤ δ
    rw [sub_self, LaurentExpansion.untiltFieldNorm_zero hC hξ]; exact bot_le
  mul_mem' := by
    intro a b ha hb
    show untiltFieldNorm V ξ ((a : UntiltField V ξ) * b - 1) ≤ δ
    have e : (a : UntiltField V ξ) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [e]
    refine (LaurentExpansion.norm_add_le_max hC hξ _ _).trans (max_le ?_ ha)
    rw [LaurentExpansion.untiltFieldNorm_mul hC hξ, untiltFieldNorm_eq_one_of_sub_one_le hC hξ hδ ha, one_mul]; exact hb
  inv_mem' := by
    intro a ha
    show untiltFieldNorm V ξ (((a⁻¹ : (UntiltField V ξ)ˣ) : UntiltField V ξ) - 1) ≤ δ
    have e : ((a⁻¹ : (UntiltField V ξ)ˣ) : UntiltField V ξ) - 1 = ((a⁻¹ : (UntiltField V ξ)ˣ) : UntiltField V ξ) * (1 - a) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    have hn : untiltFieldNorm V ξ ((a⁻¹ : (UntiltField V ξ)ˣ) : UntiltField V ξ) = 1 := by
      have h := LaurentExpansion.untiltFieldNorm_mul hC hξ ((a⁻¹ : (UntiltField V ξ)ˣ) : UntiltField V ξ) a
      rw [Units.inv_mul, untiltFieldNorm_one hC hξ, untiltFieldNorm_eq_one_of_sub_one_le hC hξ hδ ha, mul_one] at h
      exact h.symm
    rw [e, LaurentExpansion.untiltFieldNorm_mul hC hξ, hn, one_mul, untiltFieldNorm_sub_comm hC hξ]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.untiltFieldNorm_prod_zpow_sub_one_le (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {δ : ℝ≥0} (hδ : δ < 1) {l : ℕ} (γ : Fin l → (UntiltField V ξ)ˣ)
    (hγ : ∀ i, untiltFieldNorm V ξ ((γ i : UntiltField V ξ) - 1) ≤ δ) (d : Fin l →₀ ℤ) :
    untiltFieldNorm V ξ (((∏ i, γ i ^ d i : (UntiltField V ξ)ˣ) : UntiltField V ξ) - 1) ≤ δ :=
  (unitsNearOneSubgroup hC hξ hδ).prod_mem fun i _ => (unitsNearOneSubgroup hC hξ hδ).zpow_mem (hγ i) (d i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {δ : ℝ≥0} (hδ : δ < 1) {a b : UntiltField V ξ}
    (hab : untiltFieldNorm V ξ (a - b) ≤ δ) (hb : untiltFieldNorm V ξ b ≤ 1) :
    untiltFieldNorm V ξ a ≤ 1 ∧ (untiltFieldNorm V ξ a < 1 ↔ untiltFieldNorm V ξ b < 1) := by
  have h1 := LaurentExpansion.norm_add_le_max hC hξ (a - b) b
  rw [sub_add_cancel] at h1
  have h2 := LaurentExpansion.norm_add_le_max hC hξ (b - a) a
  rw [sub_add_cancel, untiltFieldNorm_sub_comm hC hξ] at h2
  have hd : untiltFieldNorm V ξ (a - b) < 1 := lt_of_le_of_lt hab hδ
  refine ⟨h1.trans (max_le hd.le hb), ⟨fun ha => ?_, fun hb' => ?_⟩⟩
  · exact lt_of_le_of_lt h2 (max_lt hd ha)
  · exact lt_of_le_of_lt h1 (max_lt hd hb')
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
