import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartLiftTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NormalizedBlowupPoints
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionInTube

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem untiltFieldNorm_cast {ξ₁ ξ₂ : WittVector p O} (h : ξ₁ = ξ₂) (z : UntiltField Vp ξ₂) :
    untiltFieldNorm Vp ξ₁ (cast (congrArg (UntiltField Vp) h.symm) z) = untiltFieldNorm Vp ξ₂ z := by
  subst h; rfl

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (T : Set K) : spanIn R T ⊆ spanIn R' T := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  change x ∈ Submodule.span R' T
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨(r : K), h r.2⟩ : R') • y := rfl
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem pullback_pullback_subset_pullback (W X : PointSpace k K) (π : IdealSheaf k K) (R' : Subalgebra k K) :
    pullback W (pullback X π) R' ⊆ pullback X π R' := by
  intro x hx
  change x ∈ Submodule.span R' _ at hx
  have hsub : {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ pullback X π R} ⊆ (Submodule.span R' {f | ∃ R ∈ X, Dominates R' R ∧ f ∈ π R} : Set K) := by
    rintro f ⟨R, -, hd, hf⟩
    refine spanIn_mono hd.1 _ ?_
    change f ∈ Submodule.span R _ at hf
    refine Submodule.span_mono ?_ hf
    rintro g ⟨R₂, hR₂, hd₂, hg⟩
    exact ⟨R₂, hR₂, dominates_trans hd hd₂, hg⟩
  exact (Submodule.span_le.2 hsub) hx

theorem pullback_subset_pullback_pullback {W X : PointSpace k K} (π : IdealSheaf k K) {R : Subalgebra k K} (hR : R ∈ W) :
    pullback X π R ⊆ pullback W (pullback X π) R := fun x hx =>
  Submodule.subset_span ⟨R, hR, dominates_refl R, hx⟩

theorem exists_isCenter_mem_spec (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) :
    ∃ R ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∀ b ∈ A, P.seminorm b = 1 → b⁻¹ ∈ R := by
  have hAP : ∀ a ∈ A, a ∈ P.R := fun a ha => (hA a ha).1
  have hAball : A ≤ unitBall hC P := fun a ha => hA a ha
  have := isLocalRing_unitBall hC P
  let q' : Ideal A := Ideal.comap (Subalgebra.inclusion hAball).toRingHom
    (IsLocalRing.maximalIdeal (unitBall hC P))
  have hq' : q'.IsPrime := Ideal.IsPrime.comap _
  have hU1 : ∀ a : K, a ∈ P.R → P.seminorm a ≤ 1 → (IsUnitIn (unitBall hC P) a ↔ P.seminorm a = 1) := by
    intro a haP ha1
    constructor
    · intro hu
      have hb : a⁻¹ ∈ P.R ∧ P.seminorm a⁻¹ ≤ 1 := hu.2.2
      have hi := seminorm_inv_mul_self hC P ⟨haP, hu.2.1, hb.1⟩
      have := hb.2
      nlinarith [seminorm_nonneg hC P a, seminorm_nonneg hC P a⁻¹]
    · exact isUnitIn_unitBall_of_seminorm_eq_one hC P haP
  have hmem : ∀ a : A, a ∈ q' ↔ P.seminorm a < 1 := by
    intro a
    show (Subalgebra.inclusion hAball a) ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit]
    change ¬ IsUnitIn _ (a : K) ↔ _
    rw [hU1 a (hA a a.2).1 (hA a a.2).2]
    exact ⟨fun h => lt_of_le_of_ne (hA a a.2).2 h, fun h h' => h.ne h'⟩
  let R : Subalgebra k K := localizationAt A q'
  have hRsp : R ∈ spec A := ⟨q', hq', rfl⟩
  have hb1 : ∀ b : A, b ∉ q' → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((hmem b).2 h))
  have hRP : R ≤ P.R := by
    show localizationAt A q' ≤ P.R
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP x hx
    · exact (isUnitIn_support_of_seminorm_ne_zero hC P (hAP b b.2) (by rw [hb1 b hb]; exact one_ne_zero)).2.2
  have hle1 : ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f = 1 → IsUnitIn R f) := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q' hq' f hf
    have hfa : P.seminorm f = P.seminorm a := by
      have := seminorm_mul hC P (hRP hf) (hAP b b.2)
      rw [e, hb1 b hb, mul_one] at this
      exact this.symm
    refine ⟨hfa ▸ (hA a a.2).2, fun hf1 => ?_⟩
    have ha : a ∉ q' := fun h => by have := (hmem a).1 h; rw [← hfa, hf1] at this; exact lt_irrefl _ this
    have hf0 : f ≠ 0 := fun h => by rw [h, seminorm_zero hC P] at hf1; exact zero_ne_one hf1
    have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    refine ⟨hf, hf0, ?_⟩
    have ex : f⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q' ha)
  have hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
    refine ⟨hRP, fun f hf => ⟨(hle1 f hf).1, fun hlt hU => ?_, fun hnU => ?_⟩⟩
    · have hi := seminorm_inv_mul_self hC P (isUnitIn_of_le hRP hU)
      have h2 := (hle1 _ hU.2.2).1
      nlinarith [seminorm_nonneg hC P f, seminorm_nonneg hC P f⁻¹]
    · by_contra h
      exact hnU ((hle1 f hf).2 (le_antisymm (hle1 f hf).1 (not_lt.1 h)))
  refine ⟨R, hRsp, hcR, fun b hb hv => ?_⟩
  have hq : (⟨b, hb⟩ : A) ∉ q' := fun h => by have := (hmem _).1 h; rw [hv] at this; exact lt_irrefl _ this
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q' hq

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionInTube
