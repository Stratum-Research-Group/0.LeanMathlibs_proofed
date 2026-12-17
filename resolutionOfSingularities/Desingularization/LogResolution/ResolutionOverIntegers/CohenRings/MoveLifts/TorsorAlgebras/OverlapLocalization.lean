import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.OverlapMap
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

lemma chartElementFraction_mul_localizationMk (s₂ : c₂.A) (s d c : c₁.A) (y : unitImageSubmonoid u₁) (hy : (y : TorsorAlgebra p c₁.C J₁ r₁) = ofChartAlgebra p c₁ J₁ r₁ d)
    (h : chartElement c₂ s₂ * chartElement c₁ s = chartElement c₁ c * chartElement c₁ d) :
    chartElementFraction hC s₂ * IsLocalization.mk' (LocalizationAtUnitImage u₁) (ofChartAlgebra p c₁ J₁ r₁ s) y = algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ c) := by
  rw [chartElementFraction, ← IsLocalization.mk'_mul, ← ofChartAlgebra_mul]
  apply localizationMk_ofChartAlgebra_eq_algebraMap (d := reprDenominator hC s₂ * d)
  · rw [Submonoid.coe_mul, hy, ofChartAlgebra_mul]; rfl
  · rw [chartElement_mul, chartElement_mul, ← chartElement_mul_reprDenominator hC s₂]; linear_combination chartElement c₁ (reprDenominator hC s₂) * h

omit [Fact p.Prime] in
lemma exists_eq_inl_or_exists_eq_inr {α β : Type u} (x : α ⊕ β) : (∃ a, x = Sum.inl a) ∨ ∃ b, x = Sum.inr b := by
  rcases x with a | b
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

lemma overlapMap_torsorCoord (k : Fin r) : overlapMap hC (torsorCoord p c₂.C J₂ lab₂ k) = algebraMap _ _ (torsorCoord p c₁.C J₁ lab₁ k) := by
  have he := chartElement_coordNumerator_mul_componentEquation hC k
  have hq : ∀ v, lab₂ k = v →
      overlapMap hC (torsorVar p c₂.C J₂ r₂ v) = algebraMap _ _ (torsorVar p c₁.C J₁ r₁ (lab₁ k)) * coordRatio hC k :=
    fun v h => overlapMap_torsorVar hC k v h
  have hzq : ∀ c : c₁.A, chartElement c₁ (coordNumerator hC k) = chartElement c₁ c * chartElement c₁ (coordDenominator hC k) →
      coordRatio hC k = algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ c) :=
    fun c h => localizationMk_ofChartAlgebra_eq_algebraMap _ _ _ _ rfl h
  have hfq : ∀ (s₂ : c₂.A) (c : c₁.A), chartElement c₂ s₂ * chartElement c₁ (coordNumerator hC k) = chartElement c₁ c * chartElement c₁ (coordDenominator hC k) →
      chartElementFraction hC s₂ * coordRatio hC k = algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ c) :=
    fun s₂ c h => chartElementFraction_mul_localizationMk hC s₂ _ _ c _ rfl h
  obtain ⟨i, h₂⟩ | ⟨e, h₂⟩ := exists_eq_inl_or_exists_eq_inr (lab₂ k) <;> obtain ⟨j, h₁⟩ | ⟨e', h₁⟩ := exists_eq_inl_or_exists_eq_inr (lab₁ k)
  all_goals simp only [torsorCoord, componentEquation, h₁, h₂, ofChartRing_coord] at he hq ⊢
  · rw [map_mul, map_mul, overlapMap_ofChartAlgebra, hq _ rfl, ← hfq (c₂.xA i) (c₁.xA j) (by rw [mul_comm]; exact he)]
    ring
  · have := hfq (c₂.xA i) 1 (by rw [chartElement_one, mul_comm]; exact he)
    rw [ofChartAlgebra_one, map_one] at this
    rw [map_mul, overlapMap_ofChartAlgebra, hq _ rfl]
    linear_combination (algebraMap _ (LocalizationAtUnitImage u₁) (torsorVar p c₁.C J₁ r₁ (Sum.inr e'))) * this
  · rw [hq _ rfl, hzq (c₁.xA j) (by rw [← he, mul_one]), map_mul, mul_comm]
  · rw [hq _ rfl, hzq 1 (by rw [chartElement_one, ← he, mul_one]), ofChartAlgebra_one, map_one, mul_one]

lemma isUnit_of_isUnit_localizationLift (x : LocalizationAtUnitImage u₁) (h : IsUnit (localizationLift u₁ x)) : IsUnit x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (unitImageSubmonoid u₁) x
  have h1 := localizationLift_localizationMk_mul (u₁ := u₁) a y
  have ha : IsUnit (u₁ a) := by rw [← h1]; exact h.mul (show IsUnit (u₁ y) from y.2)
  refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' _ (y : TorsorAlgebra p c₁.C J₁ r₁) (⟨a, ha⟩ : unitImageSubmonoid u₁), ?_⟩
  rw [← IsLocalization.mk'_mul, mul_comm a, IsLocalization.mk'_eq_iff_eq_mul, one_mul, Submonoid.coe_mul]

lemma ringHom_ext_of_comp_overlapMap {B : Type u} [CommRing B] (g₁ g₂ : LocalizationAtUnitImage u₁ →+* B) (h : g₁.comp (overlapMap hC) = g₂.comp (overlapMap hC)) :
    g₁ = g₂ := by
  have ho : ∀ z, g₁ (overlapMap hC z) = g₂ (overlapMap hC z) := fun z => RingHom.congr_fun h z
  have canc : ∀ a b : LocalizationAtUnitImage u₁, IsUnit b → g₁ b = g₂ b → g₁ (a * b) = g₂ (a * b) → g₁ a = g₂ a := by
    intro a b hb hgb hab
    rw [map_mul, map_mul, hgb] at hab
    exact (hb.map g₂).mul_left_injective hab
  have hS : ∀ s : c₁.A, g₁ (algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ s)) = g₂ (algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ s)) := by
    intro s
    obtain ⟨s₂, d₂, hu, hs⟩ := hC.z21 s
    have hunit : IsUnit (chartElementFraction hC d₂) := isUnit_of_isUnit_localizationLift _ (by rw [localizationLift_chartElementFraction]; exact hu)
    have hm : algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ s) * chartElementFraction hC d₂ = chartElementFraction hC s₂ := by
      rw [chartElementFraction_eq_localizationMk hC s₂ (s * reprNumerator hC d₂) (reprDenominator hC d₂) (reprDenominatorMem hC d₂) rfl
        (by rw [← hs, chartElement_mul, ← chartElement_mul_reprDenominator hC d₂]; ring), ofChartAlgebra_mul]
      exact IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _
    refine canc _ _ hunit ?_ ?_
    · rw [← overlapMap_ofChartAlgebra]; exact ho _
    · rw [hm, ← overlapMap_ofChartAlgebra]; exact ho _
  have hZ : ∀ k, g₁ (coordRatio hC k) = g₂ (coordRatio hC k) := by
    intro k
    have hd : IsUnit (algebraMap (TorsorAlgebra p c₁.C J₁ r₁) (LocalizationAtUnitImage u₁) (ofChartAlgebra p c₁ J₁ r₁ (coordDenominator hC k))) :=
      IsLocalization.map_units _ (coordDenominatorMem hC k)
    have hsp : coordRatio hC k * algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ (coordDenominator hC k)) =
        algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ (coordNumerator hC k)) := IsLocalization.mk'_spec _ _ _
    refine canc _ _ hd (hS _) ?_
    rw [hsp]; exact hS _
  have hL : ∀ v, g₁ (algebraMap _ _ (torsorVar p c₁.C J₁ r₁ v)) = g₂ (algebraMap _ (LocalizationAtUnitImage u₁) (torsorVar p c₁.C J₁ r₁ v)) := by
    intro v
    have hv : lab₁ (lab₁.symm v) = v := Equiv.apply_symm_apply _ _
    have e := overlapMap_torsorVar hC (lab₁.symm v) _ rfl
    rw [torsorCoordImage, hv] at e
    refine canc _ (coordRatio hC (lab₁.symm v)) (isUnit_coordRatio hC _) (hZ _) ?_
    rw [← e]; exact ho _
  apply IsLocalization.ringHom_ext (unitImageSubmonoid u₁)
  apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p c₁.C J₁ r₁))
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨s, rfl⟩ := reduction_surjective _ a
    exact hS s
  · intro v; exact hL v

lemma overlapMap_formallyUnramified : (overlapMap hC).FormallyUnramified := by
  letI := (overlapMap hC).toAlgebra
  show Algebra.FormallyUnramified (TorsorAlgebra p c₂.C J₂ r₂) (LocalizationAtUnitImage u₁)
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f₁ f₂ _
  have e := ringHom_ext_of_comp_overlapMap hC f₁.toRingHom f₂.toRingHom
    (RingHom.ext fun x => (f₁.commutes x).trans (f₂.commutes x).symm)
  ext x
  exact RingHom.congr_fun e x

end OverlapAlgebra

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.OverlapAlgebra in
theorem existsOverlapLocalization (p : ℕ) [Fact p.Prime] : ChartGluingConditions.ExistsOverlapLocalization.{u} p := by
  intro hU Λ KV kb _ _ _ π U c₁ c₂ J₁ J₂ r r₁ r₂ lab₁ lab₂ W _ u₁ u₂ hJ hC
  refine ⟨overlapMap hC, localizationLift u₁, IsLocalization.lift_comp _, localizationLift_comp_overlapMap hC, overlapMap_torsorCoord hC, ?_⟩
  exact RingHom.FormallyUnramified.stableUnderComposition _ _ (hU kb c₂.n c₂.S c₂.C J₂ r r₂ lab₂ hJ) (overlapMap_formallyUnramified hC)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
