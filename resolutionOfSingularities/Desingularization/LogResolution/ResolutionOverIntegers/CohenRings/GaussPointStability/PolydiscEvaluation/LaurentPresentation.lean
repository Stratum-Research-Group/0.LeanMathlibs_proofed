import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentEvalSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.QuotientDistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentSubalgebra
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t₀ : Fin m → k}

theorem seminorm_eq_untiltFieldNorm_eval (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) {x : K'} (h : x ∈ P.R) : P.seminorm x = (untiltFieldNorm V P.ξ (P.η ⟨x, h⟩) : ℝ) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm, h]

variable (K) in
structure LaurentPresentationAt (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (l : ℕ) where
  A : Subalgebra k K'
  v : Fin l → K'
  hv : ∀ i, v i ≠ 0
  subalgebra_le_supportRing : A ≤ P.R
  hvR : ∀ i, v i ∈ P.R
  hviR : ∀ i, (v i)⁻¹ ∈ P.R
  pre : A →+* LaurentRing (comapBase (K := K) P.R) l
  hpre : ∀ a, laurentEval (comapBase (K := K) P.R) v hv (pre a) = a
  hterm : ∀ a d, laurentEval (comapBase (K := K) P.R) v hv (AddMonoidAlgebra.single d ((pre a).coeff d)) ∈ A

namespace LaurentPresentationAt
variable {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {l : ℕ} (D : LaurentPresentationAt K P l)

theorem algebraMap_comapBase_mem_support (_ : LaurentPresentationAt K P l) : ∀ β : comapBase (K := K) P.R, algebraMap K K' (β : K) ∈ P.R := fun β => mem_comapBase.1 β.2

noncomputable def evalAtPoint : comapBase (K := K) P.R →+* UntiltField V P.ξ := P.η.comp (baseToSubalgebraHom _ P.R D.algebraMap_comapBase_mem_support)

noncomputable def varAtPoint : Fin l → (UntiltField V P.ξ)ˣ :=
  fun i => Units.map P.η.toMonoidHom (varUnit D.hv P.R D.hvR D.hviR i)

noncomputable def twistedEval (γ : Fin l → (UntiltField V P.ξ)ˣ) : D.A →+* UntiltField V P.ξ := (laurentLift D.evalAtPoint (D.varAtPoint * γ)).comp D.pre

noncomputable def homogeneousPart (a : D.A) (d : Fin l →₀ ℤ) : K' :=
  laurentEval (comapBase (K := K) P.R) D.v D.hv (AddMonoidAlgebra.single d ((D.pre a).coeff d))

theorem laurentLift_eq_eval_laurentEvalSubalgebra (f : LaurentRing (comapBase (K := K) P.R) l) :
    laurentLift D.evalAtPoint D.varAtPoint f = P.η (laurentEvalSubalgebra _ D.hv P.R D.algebraMap_comapBase_mem_support D.hvR D.hviR f) :=
  (map_laurentEvalSubalgebra _ D.hv P.R D.algebraMap_comapBase_mem_support D.hvR D.hviR P.η f).symm

theorem laurentLift_eq_eval_of_laurentEval_mem (f : LaurentRing (comapBase (K := K) P.R) l) (h : laurentEval (comapBase (K := K) P.R) D.v D.hv f ∈ P.R) :
    laurentLift D.evalAtPoint D.varAtPoint f = P.η ⟨_, h⟩ := by
  rw [laurentLift_eq_eval_laurentEvalSubalgebra]; congr 1; exact Subtype.ext (coe_laurentEvalSubalgebra _ _ _ _ _ _ f)

theorem twistedEval_one (a : D.A) : D.twistedEval 1 a = P.η ⟨a, D.subalgebra_le_supportRing a.2⟩ := by
  rw [twistedEval, mul_one, RingHom.comp_apply, laurentLift_eq_eval_of_laurentEval_mem D _ (by rw [D.hpre]; exact D.subalgebra_le_supportRing a.2)]
  congr 1; exact Subtype.ext (D.hpre a)

theorem twistedEval_eq_sum (γ : Fin l → (UntiltField V P.ξ)ˣ) (a : D.A) :
    D.twistedEval γ a = ∑ d ∈ (D.pre a).coeff.support, P.η ⟨D.homogeneousPart a d, D.subalgebra_le_supportRing (D.hterm a d)⟩ *
      ((∏ i, γ i ^ d i : (UntiltField V P.ξ)ˣ) : UntiltField V P.ξ) := by
  rw [twistedEval, RingHom.comp_apply, map_eq_sum_single_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [laurentLift_mul_single, laurentLift_eq_eval_of_laurentEval_mem D _ (D.subalgebra_le_supportRing (D.hterm a d))]
  rfl

theorem eval_eq_sum_homogeneousPart (a : D.A) :
    P.η ⟨a, D.subalgebra_le_supportRing a.2⟩ = ∑ d ∈ (D.pre a).coeff.support, P.η ⟨D.homogeneousPart a d, D.subalgebra_le_supportRing (D.hterm a d)⟩ := by
  rw [← twistedEval_one, twistedEval_eq_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp

theorem untiltFieldNorm_twistedEval_sub_eval_le (hC : UntiltFieldIsValued V) {δ : ℝ≥0} (γ : Fin l → (UntiltField V P.ξ)ˣ) (hδ : δ < 1)
    (hγ : ∀ i, untiltFieldNorm V P.ξ ((γ i : UntiltField V P.ξ) - 1) ≤ δ) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) (a : D.A) :
    untiltFieldNorm V P.ξ (D.twistedEval γ a - P.η ⟨a, D.subalgebra_le_supportRing a.2⟩) ≤ δ := by
  rw [twistedEval_eq_sum, eval_eq_sum_homogeneousPart, ← Finset.sum_sub_distrib]
  refine LaurentExpansion.untiltFieldNorm_sum_le hC P.dist _ _ _ fun d _ => ?_
  rw [← mul_sub_one, LaurentExpansion.untiltFieldNorm_mul hC P.dist]
  have ht : untiltFieldNorm V P.ξ (P.η ⟨D.homogeneousPart a d, D.subalgebra_le_supportRing (D.hterm a d)⟩) ≤ 1 := by
    have := h1 _ (D.hterm a d)
    rw [seminorm_eq_untiltFieldNorm_eval P (D.subalgebra_le_supportRing (D.hterm a d))] at this
    exact_mod_cast this
  calc _ ≤ 1 * δ := mul_le_mul' ht (untiltFieldNorm_prod_zpow_sub_one_le hC P.dist hδ γ hγ d)
    _ = δ := one_mul _
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
