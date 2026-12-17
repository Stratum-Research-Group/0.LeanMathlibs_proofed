import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentToPowerSeries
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

theorem apply_lift_eq_twistedEval (hC : UntiltFieldIsValued V) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1) (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) (γ : Fin l → (UntiltField V P.ξ)ˣ)
    (χ : MvPowerSeries (Fin l) (UntiltRing V P.ξ) →+* UntiltField V P.ξ)
    (hχC : ∀ o, χ (MvPowerSeries.C o) = algebraMap _ _ o) (hχU : ∀ i, χ (1 + MvPowerSeries.X i) = γ i)
    (a : D.A) : χ (θ a) = D.twistedEval γ a := by
  have ho : ∀ d, ∃ o : UntiltRing V P.ξ, algebraMap _ (UntiltField V P.ξ) o = P.η ⟨D.homogeneousPart a d, D.subalgebra_le_supportRing (D.hterm a d)⟩ := by
    intro d
    have := h1 _ (D.hterm a d)
    rw [seminorm_eq_untiltFieldNorm_eval P (D.subalgebra_le_supportRing (D.hterm a d))] at this
    exact ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 (by exact_mod_cast this)
  choose o ho using ho
  set Y := ∑ d ∈ (D.pre a).coeff.support, MvPowerSeries.C (o d) *
    ((∏ i, oneAddXUnit (UntiltRing V P.ξ) i ^ d i : (MvPowerSeries (Fin l) (UntiltRing V P.ξ))ˣ) : MvPowerSeries (Fin l) (UntiltRing V P.ξ))
  have hmapU : ∀ (F : Type u) [CommRing F] (g : MvPowerSeries (Fin l) (UntiltRing V P.ξ) →+* F) (d : Fin l →₀ ℤ),
      g ((∏ i, oneAddXUnit (UntiltRing V P.ξ) i ^ d i : (MvPowerSeries (Fin l) (UntiltRing V P.ξ))ˣ) : MvPowerSeries (Fin l) (UntiltRing V P.ξ)) =
        ((∏ i, (Units.map g.toMonoidHom (oneAddXUnit (UntiltRing V P.ξ) i)) ^ d i : Fˣ) : F) := by
    intro F _ g d
    have e : (∏ i, (Units.map g.toMonoidHom (oneAddXUnit (UntiltRing V P.ξ) i)) ^ d i) =
        Units.map g.toMonoidHom (∏ i, oneAddXUnit (UntiltRing V P.ξ) i ^ d i) := by
      rw [map_prod]; simp [map_zpow]
    rw [e, Units.coe_map]; rfl
  have hY : θ a = Y := by
    apply mapUntiltField_injective
    rw [hθ, map_eq_sum_single_coeff, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [laurentToPowerSeries_single, laurentLift_eq_eval_of_laurentEval_mem D _ (D.subalgebra_le_supportRing (D.hterm a d)), map_mul, mapUntiltField, MvPowerSeries.map_C, ← mapUntiltField, ho d]
    congr 1
    rw [hmapU _ (mapUntiltField P l) d]
    simp only [unitsMap_mapUntiltField_oneAddXUnit]
  have hγ : ∀ i, Units.map χ.toMonoidHom (oneAddXUnit (UntiltRing V P.ξ) i) = γ i := fun i => Units.ext (by
    rw [Units.coe_map]; exact hχU i)
  rw [hY, map_sum, twistedEval_eq_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, hχC, ho d, hmapU _ χ d]
  simp only [hγ]

theorem algebraMap_constantCoeff_lift_eq_eval (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ)) (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) (a : D.A) :
    algebraMap _ (UntiltField V P.ξ) (MvPowerSeries.constantCoeff (θ a)) = P.η ⟨a, D.subalgebra_le_supportRing a.2⟩ := by
  have h := congrArg MvPowerSeries.constantCoeff (hθ a)
  unfold mapUntiltField at h
  rw [MvPowerSeries.constantCoeff_map, constantCoeff_laurentToPowerSeries] at h
  rw [h, ← twistedEval_one]
  rw [twistedEval, mul_one]; rfl

theorem isUnit_lift_of_untiltFieldNorm_eq_one (hC : UntiltFieldIsValued V) (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) (a : D.A) (ha : untiltFieldNorm V P.ξ (P.η ⟨a, D.subalgebra_le_supportRing a.2⟩) = 1) :
    IsUnit (θ a) := by
  haveI := (hC P.ξ P.dist).2.1
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  set o := MvPowerSeries.constantCoeff (θ a)
  have ho := algebraMap_constantCoeff_lift_eq_eval D θ hθ a
  set z := P.η ⟨a, D.subalgebra_le_supportRing a.2⟩
  have hz0 : z ≠ 0 := by
    intro h; rw [h, LaurentExpansion.untiltFieldNorm_zero hC P.dist] at ha; exact zero_ne_one ha
  have hzi : untiltFieldNorm V P.ξ z⁻¹ ≤ 1 := by
    have := LaurentExpansion.untiltFieldNorm_mul hC P.dist z z⁻¹
    rw [mul_inv_cancel₀ hz0, untiltFieldNorm_one hC P.dist, ha, one_mul] at this
    exact this.symm.le
  obtain ⟨o', ho'⟩ := ((hC P.ξ P.dist).2.2.2.2.2.2 _).1 hzi
  refine IsUnit.of_mul_eq_one o' (IsFractionRing.injective (UntiltRing V P.ξ) (UntiltField V P.ξ) ?_)
  rw [map_mul, ho, ho', mul_inv_cancel₀ hz0, map_one]

theorem exists_lift_localizationAt [FaithfulSMul k K'] (hC : UntiltFieldIsValued V) (θ : D.A →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ))
    (hθ : ∀ a, mapUntiltField P l (θ a) = D.laurentToPowerSeries (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (hu : ∀ b : D.A, b ∉ 𝔭 → untiltFieldNorm V P.ξ (P.η ⟨b, D.subalgebra_le_supportRing b.2⟩) = 1) :
    ∃ θL : localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ),
      ∀ (r : localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a := by
  let _ : Algebra D.A (localizationAt D.A 𝔭) := (Subalgebra.inclusion (le_localizationAt D.A 𝔭)).toRingHom.toAlgebra
  have hL : IsLocalization 𝔭.primeCompl (localizationAt D.A 𝔭) := NormalAffineChart.isLocalization_atPrime_localizationAt h𝔭 (le_localizationAt D.A 𝔭)
  have hU : ∀ y : 𝔭.primeCompl, IsUnit (θ y) := fun y => isUnit_lift_of_untiltFieldNorm_eq_one D hC θ hθ y (hu y y.2)
  let g : localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (UntiltRing V P.ξ) := IsLocalization.lift (M := 𝔭.primeCompl) hU
  have hg : ∀ a : D.A, g (algebraMap D.A (localizationAt D.A 𝔭) a) = θ a := fun a =>
    IsLocalization.lift_eq (M := 𝔭.primeCompl) (S := localizationAt D.A 𝔭) hU a
  refine ⟨g, fun r a b hb hr => ?_⟩
  have hb0 : (b : K') ≠ 0 := by
    intro h
    have : b = 0 := Subtype.ext h
    exact hb (this ▸ 𝔭.zero_mem)
  have hm : r * algebraMap D.A (localizationAt D.A 𝔭) b = algebraMap D.A (localizationAt D.A 𝔭) a := Subtype.ext (by
    show (r : K') * b = a
    rw [hr, div_mul_cancel₀ _ hb0])
  rw [← hg b, ← map_mul, hm, hg]
end LaurentPresentationAt
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
