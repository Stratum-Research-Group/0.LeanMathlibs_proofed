import Desingularization.WeakFactorization.ToricTowers.WeightIdeal.Monomials
import Desingularization.WeakFactorization.WallCharts.LocalWallIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan WeightIdeal

universe u

namespace WeightIdeal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem isLocalRing_of_mem_model {X : _root_.Desingularization.LogRegularModels.Model k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    IsLocalRing R := by
  obtain ⟨A, -, hRA, -⟩ := exists_chart hX hR
  obtain ⟨p, hp, rfl⟩ := hRA
  set R := Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b ∉ p, x = ((b : A) : K)⁻¹}) with hRdef
  have hA : ∀ a : A, (a : K) ∈ R := fun a => Algebra.subset_adjoin (Or.inl a.2)
  have hinv : ∀ b : A, b ∉ p → ((b : K))⁻¹ ∈ R := fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hne : ∀ b : A, b ∉ p → (b : K) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]; exact p.zero_mem
  have hfrac : ∀ y ∈ R, ∃ a s : A, s ∉ p ∧ y = (a : K) / s := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap c =>
      exact ⟨algebraMap k A c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, s, hs, rfl⟩ := hx
      obtain ⟨a', s', hs', rfl⟩ := hy
      refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
      push_cast
      field_simp [hne s hs, hne s' hs']
    | mul x y _ _ hx hy =>
      obtain ⟨a, s, hs, rfl⟩ := hx
      obtain ⟨a', s', hs', rfl⟩ := hy
      refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
      push_cast
      field_simp [hne s hs, hne s' hs']
  have hunit : ∀ y : R, (y : K) ≠ 0 → (y : K)⁻¹ ∈ R → IsUnit y := by
    intro y hy hyi
    exact ⟨⟨y, ⟨_, hyi⟩, Subtype.ext (by simp [hy]), Subtype.ext (by simp [hy])⟩, rfl⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
  intro y
  obtain ⟨a, s, hs, hy⟩ := hfrac y y.2
  by_cases ha : a ∈ p
  · right
    have has : s - a ∉ p := fun h => hs (by simpa using p.add_mem h ha)
    apply hunit
    · rw [Subalgebra.coe_sub, Subalgebra.coe_one, hy]
      rw [one_sub_div (hne s hs)]
      exact div_ne_zero (by simpa using hne _ has) (hne s hs)
    · rw [Subalgebra.coe_sub, Subalgebra.coe_one, hy, one_sub_div (hne s hs), inv_div]
      have := R.mul_mem (hA s) (hinv _ has)
      simpa [div_eq_mul_inv] using this
  · left
    apply hunit
    · rw [hy]; exact div_ne_zero (hne a ha) (hne s hs)
    · rw [hy, inv_div]
      simpa [div_eq_mul_inv] using R.mul_mem (hA s) (hinv a ha)

private theorem isUnitIn_of_isUnit {R : Subalgebra k K} {y : R} (h : IsUnit y) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (y : K) := by
  obtain ⟨u, rfl⟩ := h
  have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨(u : R).2, hne, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Rˣ) : R).2

private theorem isLocalSubalgebra_of_isLocalRing {R : Subalgebra k K} (hR : IsLocalRing R) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  intro y hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨y, hy⟩ : R) with h | h
  · exact Or.inl (isUnitIn_of_isUnit h)
  · exact Or.inr (by simpa using isUnitIn_of_isUnit h)

theorem exists_anchor_at_point [PerfectField k] (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hH : TowerHypotheses S T r) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hOv : S.LiesOver X) (hTr : TrackedAlongTower S T r X D) {R : Subalgebra k K}
    (hR : R ∈ X) :
    ∃ x ∈ S.wallSpace.space, ∃ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R x ∧ _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ _root_.Desingularization.LogRegularModels.Dominates R0 x ∧
      ∃ a, anchorOf S T r x R0 = some a ∧
      (∀ (Sg : Finset ℤ) (w : ℤ), pulledGradedIdeal S T Sg w R = coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R) ∧
      (∀ (Sg : Finset ℤ) (w : ℕ), towerWeightIdeal S T r Sg w R = _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R,
        f = g ^ S.bound * (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)}) := by
  obtain ⟨hAd, -, -, -, hV, -, -, -, -⟩ := hH
  obtain ⟨x, hx, hRx⟩ := hOv R hR
  obtain ⟨R0, hR0, hRR0, hR0x, a, ha, -⟩ := hTr x hx R hR hRx
  have hRl : IsLocalRing R := isLocalRing_of_mem_model hX hR
  have hR0l : IsLocalRing R0 := tower_point_isLocalRing T hV hR0
  have hlast : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hV (Fin.last _)).2
  have huR0 : ∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 → R1 = R0 :=
    fun R1 hR1 hd => eq_of_dominated_by_common hlast hR1 hR0 hRl hd hRR0
  have hux : ∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R0 x' → x' = x :=
    fun x' hx' hd => eq_of_dominated_by_common S.wallSpace.9 hx' hx hR0l hd hR0x
  refine ⟨x, hx, R0, hR0, hRx, hRR0, hR0x, a, ha, ?_, ?_⟩
  · intro Sg w
    have hloc := Desingularization.WeakFactorization.WallCharts.wall_ideal_local_toric k K L S hAd x hx R0
      (isLocalSubalgebra_of_isLocalRing hR0l) hR0x
    have hsum : gradedIdealSum S.weightIdeal S.bound S.sign Sg w R0 =
        gradedIdealSum (chartWeightIdeal (S.chamberIndex x)) S.bound S.sign Sg w R0 := by
      simp only [gradedIdealSum, weightedSections, hloc]
    have hpull : pulledGradedIdeal S T Sg w R =
        _root_.Desingularization.LogRegularModels.spanIn R (gradedIdealSum S.weightIdeal S.bound S.sign Sg w R0) := by
      unfold pulledGradedIdeal _root_.Desingularization.LogRegularModels.pullback
      congr 1
      ext f
      constructor
      · rintro ⟨R1, hR1, hd, hf⟩
        rwa [← huR0 R1 hR1 hd]
      · intro hf
        exact ⟨R0, hR0, hRR0, hf⟩
    rw [hpull, hsum, a.5 Sg w]
    unfold coefficientIdeal
    exact Desingularization.WeakFactorization.WallCharts.span_span_of_le hRR0.1 _
  · intro Sg w
    unfold towerWeightIdeal
    congr 1
    ext f
    constructor
    · rintro ⟨x', hx', R1, hR1, hd1, hd2, a', ha', hg⟩
      obtain rfl := huR0 R1 hR1 hd1
      obtain rfl := hux x' hx' hd2
      rw [ha] at ha'
      cases Option.some.inj ha'
      exact hg
    · intro hf
      exact ⟨x, hx, R0, hR0, hRR0, hR0x, a, ha, hf⟩

end WeightIdeal

theorem weight_ideals_trivial_away_from_base_of (k : Type u) [Field k] [PerfectField k] (hC : GoodChartOfIsChartAt k) : WeightIdealsTrivialAwayFromBase k := by
  intro K L _ _ _ _ S T r X D hH hX hOv hTr R hR h1 Sg _ hne w
  obtain ⟨x, hx, R0, hR0, hRx, hRR0, hR0x, a, -, hpull, htow⟩ :=
    WeightIdeal.exists_anchor_at_point S T r X D hH hX hOv hTr hR
  obtain ⟨hAd, hCo, hNb, -, hV, -, -, -, -⟩ := hH
  have hRl : IsLocalRing R := isLocalRing_of_mem_model hX hR
  have hR0l : IsLocalRing R0 := tower_point_isLocalRing T hV hR0
  obtain ⟨R1, hR1, hRR1, h1R1⟩ := exists_point_of_one_mem_pullback hNb hCo hRl h1
  obtain ⟨J, -, -, hsp⟩ := S.wallSpace.28
  have hx' := hx
  rw [hsp] at hx'
  obtain ⟨y, hy, -, -, -, -, -, -, hxy⟩ := hx'
  have hRy : _root_.Desingularization.LogRegularModels.Dominates R y :=
    ⟨le_trans hxy.1 hRx.1, hxy.2.trans hRx.2⟩
  have hyR1 : y = R1 := eq_of_dominated_by_common hNb hy hR1 hRl hRy hRR1
  subst hyR1
  have hxoff : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal x :=
    Submodule.subset_span ⟨y, hy, hxy, h1R1⟩
  have hS1 : ∀ l, (1 : K) ∈ S.weightIdeal l R0 := by
    intro l
    unfold WallSideData.weightIdeal _root_.Desingularization.LogRegularModels.pullback
    exact Submodule.subset_span ⟨x, hx, hR0x, S.wallSpace.27 l x hx hxoff⟩
  have hloc := Desingularization.WeakFactorization.WallCharts.wall_ideal_local_toric k K L S hAd x hx R0
    (isLocalSubalgebra_of_isLocalRing hR0l) hR0x
  have hch : ∀ l, (1 : K) ∈ chartWeightIdeal (S.chamberIndex x) l R0 := fun l => hloc l ▸ hS1 l
  have hGood : GoodChart (S.chamberIndex x) :=
    hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (hAd.2.2.2.1 x hx).1
  obtain ⟨hu1, hu2⟩ := offset_monomials_isUnit a.toric hGood S.wallSpace.21 hR0l a.characterFamily a.4 hch
  obtain ⟨l, hl⟩ := hne
  obtain ⟨m, hm, hwm, hmu⟩ := hu1 l w
  have hcoef : (1 : K) ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R := by
    unfold coefficientIdeal
    exact one_mem_span_of_unit ⟨_, ⟨m, hm, hwm ▸ hl, rfl⟩, rfl⟩ (isUnit_of_le hRR0.1 hmu)
  refine ⟨?_, ?_⟩
  · rw [hpull Sg w]
    exact hcoef
  · rw [htow Sg w]
    refine one_mem_span_of_unit ⟨1, hcoef, rfl⟩ ?_
    rw [one_pow, one_mul]
    exact isUnit_of_le hRR0.1 (hu2 w)

end Desingularization.WeakFactorization.ToricTowers
