import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansion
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

namespace LaurentPresentationAt
variable {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀} {l : ℕ} (D : LaurentPresentationAt K P l)

noncomputable def mapUntiltField (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t₀) (l : ℕ) :
    MvPowerSeries (Fin l) (UntiltRing V P.ξ) →+* MvPowerSeries (Fin l) (UntiltField V P.ξ) :=
  MvPowerSeries.map (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))

theorem mapUntiltField_injective : Function.Injective (mapUntiltField P l) := by
  intro φ ψ h
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (MvPowerSeries.coeff m) h
  rw [mapUntiltField, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
  exact IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) this

theorem unitsMap_mapUntiltField_oneAddXUnit (i : Fin l) : Units.map (mapUntiltField P l).toMonoidHom (oneAddXUnit (UntiltRing V P.ξ) i) = oneAddXUnit (UntiltField V P.ξ) i :=
  Units.ext (by simp [coe_oneAddXUnit, mapUntiltField, MvPowerSeries.map_X])

noncomputable def laurentToPowerSeries : LaurentRing (comapBase (K := K) P.R) l →+* MvPowerSeries (Fin l) (UntiltField V P.ξ) :=
  laurentLift ((MvPowerSeries.C (σ := Fin l)).comp D.evalAtPoint)
    (fun i => Units.map (MvPowerSeries.C (σ := Fin l)).toMonoidHom (D.varAtPoint i) * oneAddXUnit (UntiltField V P.ξ) i)

theorem laurentToPowerSeries_single (d : Fin l →₀ ℤ) (β : comapBase (K := K) P.R) :
    D.laurentToPowerSeries (AddMonoidAlgebra.single d β) = MvPowerSeries.C (laurentLift D.evalAtPoint D.varAtPoint (AddMonoidAlgebra.single d β)) *
      ((∏ i, oneAddXUnit (UntiltField V P.ξ) i ^ d i : (MvPowerSeries (Fin l) (UntiltField V P.ξ))ˣ) : MvPowerSeries (Fin l) (UntiltField V P.ξ)) := by
  have h := laurentLift_mul_single ((MvPowerSeries.C (σ := Fin l)).comp D.evalAtPoint)
    (fun i => Units.map (MvPowerSeries.C (σ := Fin l)).toMonoidHom (D.varAtPoint i)) (fun i => oneAddXUnit (UntiltField V P.ξ) i) d β
  have e1 : (fun i => Units.map (MvPowerSeries.C (σ := Fin l)).toMonoidHom (D.varAtPoint i) * oneAddXUnit (UntiltField V P.ξ) i) =
      (fun i => Units.map (MvPowerSeries.C (σ := Fin l)).toMonoidHom (D.varAtPoint i)) * (fun i => oneAddXUnit (UntiltField V P.ξ) i) := rfl
  rw [laurentToPowerSeries, e1, h, ← comp_laurentLift]; rfl

theorem constantCoeff_laurentToPowerSeries (f : LaurentRing (comapBase (K := K) P.R) l) : MvPowerSeries.constantCoeff (D.laurentToPowerSeries f) = laurentLift D.evalAtPoint D.varAtPoint f := by
  rw [← RingHom.comp_apply, laurentToPowerSeries, comp_laurentLift]
  have e1 : (MvPowerSeries.constantCoeff (σ := Fin l) (R := UntiltField V P.ξ)).comp ((MvPowerSeries.C (σ := Fin l)).comp D.evalAtPoint) = D.evalAtPoint :=
    RingHom.ext fun β => by simp
  have e2 : (fun i => Units.map (MvPowerSeries.constantCoeff (σ := Fin l) (R := UntiltField V P.ξ)).toMonoidHom
      (Units.map (MvPowerSeries.C (σ := Fin l)).toMonoidHom (D.varAtPoint i) * oneAddXUnit (UntiltField V P.ξ) i)) = D.varAtPoint :=
    funext fun i => Units.ext (by simp [coe_oneAddXUnit, MvPowerSeries.constantCoeff_X])
  rw [e1, e2]

theorem exists_mapUntiltField_eq_laurentToPowerSeries (hC : UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) (a : D.A) :
    ∃ y, mapUntiltField P l y = D.laurentToPowerSeries (D.pre a) := by
  rw [map_eq_sum_single_coeff]
  have ho : ∀ d, ∃ o : UntiltRing V P.ξ, algebraMap _ (UntiltField V P.ξ) o = P.η ⟨D.homogeneousPart a d, D.subalgebra_le_supportRing (D.hterm a d)⟩ := by
    intro d
    have := h1 _ (D.hterm a d)
    rw [seminorm_eq_untiltFieldNorm_eval P (D.subalgebra_le_supportRing (D.hterm a d))] at this
    exact ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 (by exact_mod_cast this)
  choose o ho using ho
  refine ⟨∑ d ∈ (D.pre a).coeff.support, MvPowerSeries.C (o d) *
    ((∏ i, oneAddXUnit (UntiltRing V P.ξ) i ^ d i : (MvPowerSeries (Fin l) (UntiltRing V P.ξ))ˣ) : MvPowerSeries (Fin l) (UntiltRing V P.ξ)), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [laurentToPowerSeries_single, laurentLift_eq_eval_of_laurentEval_mem D _ (D.subalgebra_le_supportRing (D.hterm a d)), map_mul, mapUntiltField, MvPowerSeries.map_C, ← mapUntiltField, ho d]
  congr 1
  have e : (∏ i, (Units.map (mapUntiltField P l).toMonoidHom (oneAddXUnit (UntiltRing V P.ξ) i)) ^ d i) =
      Units.map (mapUntiltField P l).toMonoidHom (∏ i, oneAddXUnit (UntiltRing V P.ξ) i ^ d i) := by
    rw [map_prod]; simp [map_zpow]
  simp only [unitsMap_mapUntiltField_oneAddXUnit] at e
  rw [e, Units.coe_map]; rfl

theorem exists_ringHom_lift_laurentToPowerSeries (hC : UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) :
    ∃ θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ), ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a) :=
  exists_ringHom_comp_eq_of_injective (mapUntiltField P l) mapUntiltField_injective (D.laurentToPowerSeries.comp D.pre) (D.exists_mapUntiltField_eq_laurentToPowerSeries hC h1)
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
