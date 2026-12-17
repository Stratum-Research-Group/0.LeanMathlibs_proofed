import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff {R : Subalgebra k K} (x : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_mono {R S : Subalgebra k K} (hRS : R ≤ S) {x : K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn S x :=
  ⟨hRS h.1, h.2.1, hRS h.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.eq_of_dominates {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) {S : Subalgebra k K} [IsLocalRing S] {R R' : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates S R) (d' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates S R') : R = R' := by
  let L : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  have dO : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O S := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact hW.2 R hR R' hR' O (fun x => B.mem_or_inv_mem x) ⟨d.1.trans dO.1, d.2.trans dO.2⟩
    ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.idealSheaf_subset {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal W J) {R : Subalgebra k K}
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
  | mem y hy => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.le_of_mem_spec hRA (hS hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_chart {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_dominated_of_mem_normalizedBlowup {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X J) :
    ∃ R₀ ∈ X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, hR₀, hd⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).mul x hx y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_add_le (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).add x hx y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_one (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : P.seminorm 1 = 1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (x : K) : 0 ≤ P.seminorm x := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).nonneg x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_eq_zero_iff (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x : K} (hx : x ∈ P.R) : P.seminorm x = 0 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R x :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).supp x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : P.seminorm 0 = 0 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_eq_zero_iff hC P (zero_mem _)).2 fun h => h.2.1 rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_neg (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x : K} (hx : x ∈ P.R) : P.seminorm (-x) = P.seminorm x := by
  have hm : (-1 : K) ∈ P.R := neg_mem (one_mem _)
  have h1 : P.seminorm (-1) = 1 := by
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P hm hm
    rw [neg_one_mul, neg_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_one hC P] at e
    nlinarith [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P (-1)]
  rw [neg_eq_neg_one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P hm hx, h1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_inv_mul (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R x) : P.seminorm x⁻¹ * P.seminorm x = 1 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P hx.2.2 hx.1, inv_mul_cancel₀ hx.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_one hC P]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_seminorm_ne_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x : K} (hx : x ∈ P.R) (h : P.seminorm x ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R x := by
  by_contra h'; exact h ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_eq_zero_iff hC P hx).2 h')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_le_of_mem_spanIn (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {R : Subalgebra k K} (hR : R ≤ P.R)
    (h1 : ∀ f ∈ R, P.seminorm f ≤ 1) {T : Set K} (hT : T ⊆ P.R) {b : ℝ} (hb : 0 ≤ b)
    (hTb : ∀ t ∈ T, P.seminorm t ≤ b) : ∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T, P.seminorm f ≤ b := by
  have key : ∀ f ∈ Submodule.span R T, f ∈ P.R ∧ P.seminorm f ≤ b := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact ⟨hT hx, hTb x hx⟩
    | zero => exact ⟨zero_mem _, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_zero hC P]; exact hb⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_add_le hC P hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
    | smul r x _ hx =>
      have hrR : (r : K) ∈ P.R := hR r.2
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem hrR hx.1, ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P hrR hx.1]
      exact (mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P x) (h1 r r.2)).trans hx.2
  exact fun f hf => (key f hf).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isLocalRing_valuationSubalgebra (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : IsLocalRing P.R := by
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) := (hC P.ξ P.dist).2.1
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : P.η a = 0
  · right
    have h1 : P.η (1 - a) ≠ 0 := by rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff (1 - a)).1 (not_not.1 (mt (P.ker (1 - a)).2 h1))
  · left
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff a).1 (not_not.1 (mt (P.ker a).2 h))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : Subalgebra k K where
  carrier := {x | x ∈ P.R ∧ P.seminorm x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P ha hb]
    nlinarith [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P a, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P b]
  add_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨add_mem ha hb, (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_add_le hC P ha hb).trans (max_le ha1 hb1)⟩
  algebraMap_mem' c := ⟨P.R.algebraMap_mem c, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P).triv c⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_ballSubalgebra (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {x : K} (hx : x ∈ P.R) (h1 : P.seminorm x = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra hC P) x := by
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_seminorm_ne_zero hC P hx (by rw [h1]; exact one_ne_zero)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_inv_mul hC P hu
  rw [h1, mul_one] at this
  exact ⟨⟨hx, h1.le⟩, hu.2.1, ⟨hu.2.2, this.le⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isLocalRing_ballSubalgebra (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra hC P) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨hx, hx1⟩ := a.2
  rcases hx1.lt_or_eq with h | h
  · right
    have hm : (1 : K) - a ∈ P.R := sub_mem (one_mem _) hx
    have e1 : P.seminorm (1 - a) ≤ 1 := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_add_le hC P (one_mem _) (neg_mem hx)
      rw [← sub_eq_add_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_one hC P, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_neg hC P hx] at this
      exact this.trans (max_le le_rfl hx1)
    have e2 : 1 ≤ P.seminorm (1 - a) := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_add_le hC P hm hx
      rw [sub_add_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_one hC P] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · linarith
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff (1 - a)).1 (by push_cast; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_ballSubalgebra hC P hm (le_antisymm e1 e2))
  · left
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff a).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_ballSubalgebra hC P hx h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra_dominates (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {R : Subalgebra k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra hC P) R := by
  refine ⟨fun x hx => ⟨c.1 hx, (c.2 x hx).1⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨⟨c.1 hx, (c.2 x hx).1⟩, fun hu => ?_⟩
  have hlt := (c.2 x hx).2.2 hnu
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_inv_mul hC P ⟨c.1 hx, hu.2.1, hu.2.2.1⟩
  have h2 := hu.2.2.2
  nlinarith [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P x, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P x⁻¹]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.center_unique (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K)
    {R R' : Subalgebra k K} (hR : R ∈ W) (hR' : R' ∈ W) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R') : R = R' := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isLocalRing_ballSubalgebra hC P
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.eq_of_dominates hW hR hR' (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra_dominates hC P c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra_dominates hC P c')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isCenterOf_of_dominates (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {R R₀ : Subalgebra k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₀ := by
  refine ⟨d.1.trans c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  exact ⟨fun h h0 => h (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_mono d.1 h0), fun h h0 => (d.2 ⟨hf, h⟩).2 h0⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
