import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {x : K} (h : IsUnitIn R x) : IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_dominates_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {S : Subalgebra k K} [IsLocalRing S] {R R' : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (d : Dominates S R) (d' : Dominates S R') : R = R' := by
  let L : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  have dO : Dominates O S := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact hW.2 R hR R' hR' O (fun x => B.mem_or_inv_mem x) ⟨d.1.trans dO.1, d.2.trans dO.2⟩
    ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  have hR2 := hR
  rw [e] at hR2
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR2
  obtain ⟨S, -, hS, -, eS⟩ := hJ A (hc A hA) (by rw [e]; exact Set.subset_biUnion_of_mem hA)
  rw [eS R hRA]
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact le_of_mem_spec hRA (hS hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isNormalAffineChart_mem_spec {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_dominates_of_mem_normalizedBlowup {X : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup X J) :
    ∃ R₀ ∈ X, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, hR₀, hd⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_mul (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).mul x hx y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_add_le_max (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).add x hx y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_one (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : P.seminorm 1 = 1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) (x : K) : 0 ≤ P.seminorm x :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).nonneg x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_eq_zero_iff_not_isUnitIn (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) : P.seminorm x = 0 ↔ ¬ IsUnitIn P.R x :=
  (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).supp x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_zero (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : P.seminorm 0 = 0 :=
  (seminorm_eq_zero_iff_not_isUnitIn hC P (zero_mem _)).2 fun h => h.2.1 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_neg (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) : P.seminorm (-x) = P.seminorm x := by
  have hm : (-1 : K) ∈ P.R := neg_mem (one_mem _)
  have h1 : P.seminorm (-1) = 1 := by
    have e := seminorm_mul hC P hm hm
    rw [neg_one_mul, neg_neg, seminorm_one hC P] at e
    nlinarith [seminorm_nonneg hC P (-1)]
  rw [neg_eq_neg_one_mul, seminorm_mul hC P hm hx, h1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_inv_mul_self (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : IsUnitIn P.R x) : P.seminorm x⁻¹ * P.seminorm x = 1 := by
  rw [← seminorm_mul hC P hx.2.2 hx.1, inv_mul_cancel₀ hx.2.1, seminorm_one hC P]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_support_of_seminorm_ne_zero (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) (h : P.seminorm x ≠ 0) :
    IsUnitIn P.R x := by
  by_contra h'; exact h ((seminorm_eq_zero_iff_not_isUnitIn hC P hx).2 h')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_le_of_mem_spanIn (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {R : Subalgebra k K} (hR : R ≤ P.R)
    (h1 : ∀ f ∈ R, P.seminorm f ≤ 1) {T : Set K} (hT : T ⊆ P.R) {b : ℝ} (hb : 0 ≤ b)
    (hTb : ∀ x ∈ T, P.seminorm x ≤ b) : ∀ f ∈ spanIn R T, P.seminorm f ≤ b := by
  have key : ∀ f ∈ Submodule.span R T, f ∈ P.R ∧ P.seminorm f ≤ b := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact ⟨hT hx, hTb x hx⟩
    | zero => exact ⟨zero_mem _, by rw [seminorm_zero hC P]; exact hb⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (seminorm_add_le_max hC P hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
    | smul r x _ hx =>
      have hrR : (r : K) ∈ P.R := hR r.2
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem hrR hx.1, ?_⟩
      rw [seminorm_mul hC P hrR hx.1]
      exact (mul_le_of_le_one_left (seminorm_nonneg hC P x) (h1 r r.2)).trans hx.2
  exact fun f hf => (key f hf).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_eq_zero_of_mem_spanIn (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {T : Set K} (hT : T ⊆ P.R)
    (hT0 : ∀ x ∈ T, P.seminorm x = 0) : ∀ f ∈ spanIn P.R T, P.seminorm f = 0 := by
  have key : ∀ f ∈ Submodule.span P.R T, f ∈ P.R ∧ P.seminorm f = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact ⟨hT hx, hT0 x hx⟩
    | zero => exact ⟨zero_mem _, seminorm_zero hC P⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, le_antisymm ?_ (seminorm_nonneg hC P _)⟩
      have := seminorm_add_le_max hC P hx.1 hy.1
      rw [hx.2, hy.2, max_self] at this
      exact this
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem r.2 hx.1, ?_⟩
      rw [seminorm_mul hC P r.2 hx.1, hx.2, mul_zero]
  exact fun f hf => (key f hf).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isLocalRing_support (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : IsLocalRing P.R := by
  haveI : IsDomain (UntiltRing Vp P.ξ) := (hC P.ξ P.dist).2.1
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : P.η a = 0
  · right
    have h1 : P.η (1 - a) ≠ 0 := by rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero
    exact (isUnitIn_iff_isUnit (1 - a)).1 (not_not.1 (_root_.mt (P.ker (1 - a)).2 h1))
  · left
    exact (isUnitIn_iff_isUnit a).1 (not_not.1 (_root_.mt (P.ker a).2 h))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : Subalgebra k K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [seminorm_mul hC P ha hb]
    nlinarith [seminorm_nonneg hC P a, seminorm_nonneg hC P b]
  add_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨add_mem ha hb, (seminorm_add_le_max hC P ha hb).trans (max_le ha1 hb1)⟩
  algebraMap_mem' c := ⟨P.R.algebraMap_mem c, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P).triv c⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_unitBall_of_seminorm_eq_one (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {x : K} (hx : x ∈ P.R) (h1 : P.seminorm x = 1) :
    IsUnitIn (unitBall hC P) x := by
  have hu := isUnitIn_support_of_seminorm_ne_zero hC P hx (by rw [h1]; exact one_ne_zero)
  have := seminorm_inv_mul_self hC P hu
  rw [h1, mul_one] at this
  exact ⟨⟨hx, h1.le⟩, hu.2.1, ⟨hu.2.2, this.le⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isLocalRing_unitBall (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) : IsLocalRing (unitBall hC P) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨hx, hx1⟩ := a.2
  rcases hx1.lt_or_eq with h | h
  · right
    have hm : (1 : K) - a ∈ P.R := sub_mem (one_mem _) hx
    have e1 : P.seminorm (1 - a) ≤ 1 := by
      have := seminorm_add_le_max hC P (one_mem _) (neg_mem hx)
      rw [← sub_eq_add_neg, seminorm_one hC P, seminorm_neg hC P hx] at this
      exact this.trans (max_le le_rfl hx1)
    have e2 : 1 ≤ P.seminorm (1 - a) := by
      have := seminorm_add_le_max hC P hm hx
      rw [sub_add_cancel, seminorm_one hC P] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · linarith
    exact (isUnitIn_iff_isUnit (1 - a)).1 (by push_cast; exact isUnitIn_unitBall_of_seminorm_eq_one hC P hm (le_antisymm e1 e2))
  · left
    exact (isUnitIn_iff_isUnit a).1 (isUnitIn_unitBall_of_seminorm_eq_one hC P hx h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.dominates_unitBall_of_isCenter (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K t) {R : Subalgebra k K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : Dominates (unitBall hC P) R := by
  refine ⟨fun x hx => ⟨c.1 hx, (c.2 x hx).1⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨⟨c.1 hx, (c.2 x hx).1⟩, fun hu => ?_⟩
  have hlt := (c.2 x hx).2.2 hnu
  have := seminorm_inv_mul_self hC P ⟨c.1 hx, hu.2.1, hu.2.2.1⟩
  have h2 := hu.2.2.2
  nlinarith [seminorm_nonneg hC P x, seminorm_nonneg hC P x⁻¹]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter (hC : UntiltFieldIsValued Vp) {W : PointSpace k K} (hW : IsNormalVariety W) (P : UntiltPoint Vp k K t)
    {R R' : Subalgebra k K} (hR : R ∈ W) (hR' : R' ∈ W) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') : R = R' := by
  haveI := isLocalRing_unitBall hC P
  exact eq_of_dominates_of_mem hW hR hR' (dominates_unitBall_of_isCenter hC P c) (dominates_unitBall_of_isCenter hC P c')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isCenter_of_dominates (P : UntiltPoint Vp k K t) {R R₀ : Subalgebra k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (d : Dominates R R₀) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  exact ⟨fun h h0 => h (isUnitIn_of_le d.1 h0), fun h h0 => (d.2 ⟨hf, h⟩).2 h0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)
    {P : UntiltPoint Vp k K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ) :
    ∃ R ∈ spec c.A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  have hA : ∀ a : c.A, (a : K) ∈ P.R ∧ P.seminorm (a : K) ≤ 1 := fun a => hL.1 a a.2
  let q : Ideal c.A :=
    { carrier := {a | P.seminorm (a : K) < 1}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at ha hb ⊢
        exact lt_of_le_of_lt (seminorm_add_le_max hC P (hA a).1 (hA b).1) (max_lt ha hb)
      zero_mem' := by
        simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, seminorm_zero hC P]; exact zero_lt_one
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at ha ⊢
        rw [seminorm_mul hC P (hA r).1 (hA a).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (seminorm_nonneg hC P _) (hA r).2) ha }
  have hqmem : ∀ a : c.A, a ∈ q ↔ P.seminorm (a : K) < 1 := fun a => Iff.rfl
  have hq : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hqmem]
      simp [seminorm_one hC P]
    · intro a b hab
      rw [hqmem, Subalgebra.coe_mul, seminorm_mul hC P (hA a).1 (hA b).1] at hab
      rw [hqmem, hqmem]
      by_contra h
      push_neg at h
      have := mul_le_mul h.1 h.2 zero_le_one (seminorm_nonneg hC P _)
      linarith
  have hunit : ∀ b : c.A, b ∉ q → IsUnitIn P.R (b : K) ∧ P.seminorm (b : K) = 1 := by
    intro b hb
    rw [hqmem, not_lt] at hb
    have h1 : P.seminorm (b : K) = 1 := le_antisymm (hA b).2 hb
    exact ⟨isUnitIn_support_of_seminorm_ne_zero hC P (hA b).1 (by rw [h1]; exact one_ne_zero), h1⟩
  refine ⟨localizationAt c.A q, ⟨q, hq, rfl⟩, ?_, ?_⟩
  · unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA ⟨x, hx⟩).1
    · exact (hunit b hb).1.2.2
  · intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf
    obtain ⟨hbU, hb1⟩ := hunit b hb
    have hbinv : P.seminorm (b : K)⁻¹ = 1 := by
      have := seminorm_inv_mul_self hC P hbU
      rw [hb1, mul_one] at this; exact this
    have hv : P.seminorm ((a : K) / b) = P.seminorm (a : K) := by
      rw [div_eq_mul_inv, seminorm_mul hC P (hA a).1 hbU.2.2, hbinv, mul_one]
    have hbR : IsUnitIn (localizationAt c.A q) (b : K) := (AdjoinInverseChart.isUnitIn_localizationAt_iff hq b).2 hb
    refine ⟨by rw [hv]; exact (hA a).2, ?_⟩
    rw [hv, ← hqmem, ← not_iff_not, not_not, ← AdjoinInverseChart.isUnitIn_localizationAt_iff hq a]
    constructor
    · intro ha
      refine ⟨hf, div_ne_zero ha.2.1 hbR.2.1, ?_⟩
      rw [inv_div, div_eq_mul_inv]; exact mul_mem hbR.1 ha.2.2
    · intro hf'
      have ea : (a : K) = (a : K) / b * b := by rw [div_mul_cancel₀ _ hbR.2.1]
      refine ⟨AdjoinInverseChart.le_localizationAt c.A q a.2, fun h0 => hf'.2.1 (by rw [h0, zero_div]), ?_⟩
      rw [ea, mul_inv]; exact mul_mem hf'.2.2 hbR.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.support_mem_spec_of_le (hC : UntiltFieldIsValued Vp) {W : PointSpace k K} (hW : IsNormalVariety W) (P : UntiltPoint Vp k K t)
    (hPW : P.R ∈ W) {A : Subalgebra k K} (hAW : spec A ⊆ W) (hAP : A ≤ P.R) : P.R ∈ spec A := by
  haveI : IsDomain (UntiltRing Vp P.ξ) := (hC P.ξ P.dist).2.1
  let φ : A →+* UntiltField Vp P.ξ := (P.η : P.R →+* UntiltField Vp P.ξ).comp (Subalgebra.inclusion hAP).toRingHom
  let q : Ideal A := RingHom.ker φ
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  have hmem : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn P.R (a : K) := fun a => P.ker ⟨a, hAP a.2⟩
  have hle : localizationAt A q ≤ P.R := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP hx
    · exact (not_not.1 (_root_.mt (hmem b).2 hb)).2.2
  have hdom : Dominates P.R (localizationAt A q) := by
    refine ⟨hle, ?_⟩
    rintro x ⟨hx, hnu⟩
    refine ⟨hle hx, fun hu => hnu ?_⟩
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q hq x hx
    have hbu : IsUnitIn P.R (b : K) := not_not.1 (_root_.mt (hmem b).2 hb)
    have hau : IsUnitIn P.R (a : K) := by rw [← e]; exact isUnitIn_mul hu hbu
    have ha : a ∉ q := fun h => (hmem a).1 h hau
    refine ⟨hx, hu.2.1, ?_⟩
    have ex : x⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hbu.2.1, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q ha)
  haveI := isLocalRing_support hC P
  have e := eq_of_dominates_of_mem hW hPW (hAW ⟨q, hq, rfl⟩) ⟨le_rfl, subset_rfl⟩ hdom
  exact ⟨q, hq, e⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization
