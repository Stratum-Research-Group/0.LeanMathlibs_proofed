import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.OverlapLocalizationRepresentatives
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace OverlapAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ReductionSurjectivity

variable {p : ℕ} [Fact p.Prime] {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {π : IdealSheaf Λ KV}
  {U : PointSpace Λ KV} {c₁ c₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {J₁ : Finset (Fin c₁.n)} {J₂ : Finset (Fin c₂.n)}
  {r r₁ r₂ : ℕ} {lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁} {lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂} {W : Type u} [CommRing W]
  {u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W} {u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W}
  (hC : DefineSamePoint c₁ c₂ J₁ J₂ lab₁ lab₂ u₁ u₂)

noncomputable def coordNumerator (k : Fin r) : c₁.A := (hC.zx k).choose

noncomputable def coordDenominator (k : Fin r) : c₁.A := (hC.zx k).choose_spec.choose

lemma isUnit_coordDenominator (k : Fin r) : IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ (coordDenominator hC k))) := (hC.zx k).choose_spec.choose_spec.1

lemma isUnit_coordNumerator (k : Fin r) : IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ (coordNumerator hC k))) :=
  (hC.zx k).choose_spec.choose_spec.2.1

lemma chartElement_coordNumerator_mul_componentEquation (k : Fin r) : chartElement c₁ (coordNumerator hC k) * componentEquation c₂ J₂ lab₂ k = componentEquation c₁ J₁ lab₁ k * chartElement c₁ (coordDenominator hC k) :=
  (hC.zx k).choose_spec.choose_spec.2.2

noncomputable def coordDenominatorMem (k : Fin r) : unitImageSubmonoid u₁ := ⟨ofChartAlgebra p c₁ J₁ r₁ (coordDenominator hC k), isUnit_coordDenominator hC k⟩

noncomputable def coordNumeratorMem (k : Fin r) : unitImageSubmonoid u₁ := ⟨ofChartAlgebra p c₁ J₁ r₁ (coordNumerator hC k), isUnit_coordNumerator hC k⟩

noncomputable def coordRatio (k : Fin r) : LocalizationAtUnitImage u₁ := IsLocalization.mk' _ (ofChartAlgebra p c₁ J₁ r₁ (coordNumerator hC k)) (coordDenominatorMem hC k)

lemma isUnit_coordRatio (k : Fin r) : IsUnit (coordRatio hC k) := by
  refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' (LocalizationAtUnitImage u₁) (ofChartAlgebra p c₁ J₁ r₁ (coordDenominator hC k)) (coordNumeratorMem hC k), ?_⟩
  rw [coordRatio, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, one_mul, Submonoid.coe_mul]
  simp only [coordDenominatorMem, coordNumeratorMem]
  rw [mul_comm]

noncomputable def torsorCoordImage (k : Fin r) : LocalizationAtUnitImage u₁ :=
  algebraMap _ _ (torsorVar p c₁.C J₁ r₁ (lab₁ k)) * coordRatio hC k

lemma isUnit_torsorCoordImage (k : Fin r) : IsUnit (torsorCoordImage hC k) :=
  ((SquareZeroExtensionUniqueness.isUnit_unitCoord c₁.C J₁ r₁ (lab₁ k)).map _).mul (isUnit_coordRatio hC k)

noncomputable def evalPolynomialToLocalization : MvPolynomial (↥J₂ ⊕ Fin r₂) (QuotientPMonomial p c₂.C) →+* LocalizationAtUnitImage u₁ :=
  MvPolynomial.eval₂Hom (quotientToLocalization hC) (fun v => torsorCoordImage hC (lab₂.symm v))

lemma isUnit_evalPolynomialToLocalization_torsorDenominator : IsUnit (evalPolynomialToLocalization hC (torsorDenominator p c₂.C J₂ r₂)) := by
  have hX : ∀ v, IsUnit (evalPolynomialToLocalization hC (MvPolynomial.X v)) := fun v => by
    rw [evalPolynomialToLocalization, MvPolynomial.eval₂Hom_X']; exact isUnit_torsorCoordImage hC _
  unfold torsorDenominator
  rw [map_mul, map_prod, map_prod]
  exact (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => hX _).mul
    (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => hX _)

noncomputable def overlapMap : TorsorAlgebra p c₂.C J₂ r₂ →+* LocalizationAtUnitImage u₁ :=
  IsLocalization.Away.lift (S := TorsorAlgebra p c₂.C J₂ r₂) (torsorDenominator p c₂.C J₂ r₂) (isUnit_evalPolynomialToLocalization_torsorDenominator hC)

lemma overlapMap_algebraMap (z : MvPolynomial (↥J₂ ⊕ Fin r₂) (QuotientPMonomial p c₂.C)) : overlapMap hC (algebraMap _ _ z) = evalPolynomialToLocalization hC z :=
  IsLocalization.Away.lift_eq _ _ _

lemma overlapMap_ofChartAlgebra (s₂ : c₂.A) : overlapMap hC (ofChartAlgebra p c₂ J₂ r₂ s₂) = chartElementFraction hC s₂ := by
  rw [overlapMap_algebraMap, evalPolynomialToLocalization, MvPolynomial.eval₂Hom_C, quotientToLocalization_reductionModPMonomial]

lemma overlapMap_torsorVar (k : Fin r) (v : ↥J₂ ⊕ Fin r₂) (h : lab₂ k = v) : overlapMap hC (torsorVar p c₂.C J₂ r₂ v) = torsorCoordImage hC k := by
  rw [overlapMap_algebraMap, evalPolynomialToLocalization, MvPolynomial.eval₂Hom_X', ← h, Equiv.symm_apply_apply]

noncomputable def localizationLift (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) : LocalizationAtUnitImage u₁ →+* W := IsLocalization.lift (M := unitImageSubmonoid u₁) (g := u₁) (fun y => y.2)

lemma localizationLift_localizationMk_mul (x : TorsorAlgebra p c₁.C J₁ r₁) (y : unitImageSubmonoid u₁) : localizationLift u₁ (IsLocalization.mk' _ x y) * u₁ y = u₁ x := by
  rw [mul_comm]; exact ((IsLocalization.lift_mk'_spec _ _ _ _).mp rfl).symm

lemma localizationLift_algebraMap (x : TorsorAlgebra p c₁.C J₁ r₁) : localizationLift u₁ (algebraMap _ _ x) = u₁ x := IsLocalization.lift_eq _ _

lemma localizationLift_chartElementFraction (s₂ : c₂.A) : localizationLift u₁ (chartElementFraction hC s₂) = u₂ (ofChartAlgebra p c₂ J₂ r₂ s₂) := by
  have h1 := localizationLift_localizationMk_mul (u₁ := u₁) (ofChartAlgebra p c₁ J₁ r₁ (reprNumerator hC s₂)) (reprDenominatorMem hC s₂)
  have h2 := hC.cS (reprNumerator hC s₂) (reprDenominator hC s₂) s₂ 1 (by rw [chartElement_one, mul_one, chartElement_mul_reprDenominator])
  rw [ofChartAlgebra_one, map_one, mul_one] at h2
  apply (isUnit_reprDenominator hC s₂).mul_left_injective
  show localizationLift u₁ (chartElementFraction hC s₂) * u₁ (ofChartAlgebra p c₁ J₁ r₁ (reprDenominator hC s₂)) = u₂ (ofChartAlgebra p c₂ J₂ r₂ s₂) * _
  rw [← h2]; exact h1

lemma localizationLift_comp_overlapMap : (localizationLift u₁).comp (overlapMap hC) = u₂ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p c₂.C J₂ r₂))
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨s, rfl⟩ := reduction_surjective _ a
    simp only [RingHom.comp_apply]
    exact (congrArg (localizationLift u₁) (overlapMap_ofChartAlgebra hC s)).trans (localizationLift_chartElementFraction hC s)
  · intro v
    simp only [RingHom.comp_apply]
    have hv : lab₂ (lab₂.symm v) = v := Equiv.apply_symm_apply _ _
    have hcL := hC.cL (lab₂.symm v) (coordNumerator hC _) (coordDenominator hC _) (chartElement_coordNumerator_mul_componentEquation hC _)
    rw [hv] at hcL
    show localizationLift u₁ (overlapMap hC (torsorVar p c₂.C J₂ r₂ v)) = u₂ (torsorVar p c₂.C J₂ r₂ v)
    rw [overlapMap_torsorVar hC _ v hv, torsorCoordImage, map_mul, localizationLift_algebraMap]
    apply (isUnit_coordDenominator hC (lab₂.symm v)).mul_left_injective
    show _ * localizationLift u₁ (coordRatio hC _) * _ = _ * _
    have h3 : localizationLift u₁ (coordRatio hC (lab₂.symm v)) * u₁ (ofChartAlgebra p c₁ J₁ r₁ (coordDenominator hC (lab₂.symm v))) =
        u₁ (ofChartAlgebra p c₁ J₁ r₁ (coordNumerator hC (lab₂.symm v))) := localizationLift_localizationMk_mul _ _
    rw [mul_assoc, h3, hcL]

end OverlapAlgebra

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
