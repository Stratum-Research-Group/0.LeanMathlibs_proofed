import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ValuationAndQuotientNorm
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.quotientNorm_congr (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.span_insert, Ideal.span_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_constantCoeff_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O)
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x < 1) : Vp.v (WittVector.constantCoeff x) < 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm at hx
  have hne : ((fun c => Vp.v c) '' {c : O | x ∈ Ideal.span
      ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}).Nonempty := by
    refine ⟨_, 1, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, map_one]
    rw [Ideal.span_insert, Ideal.span_singleton_one, top_sup_eq]
    trivial
  obtain ⟨r, ⟨c, hc, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hx
  simp only [Set.mem_ofPred_eq] at hc
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.mp hc
  rw [← hyz]
  have h0 : WittVector.constantCoeff ((p : WittVector p O)) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero O p
  have ht : ∀ e : O, WittVector.constantCoeff (WittVector.teichmuller p e) = e := fun e =>
    WittVector.teichmuller_coeff_zero p e
  simp only [map_add, map_mul, ht, h0, zero_mul, add_zero]
  refine lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ?_ ?_)
  · rw [Vp.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) hr
  · rw [Vp.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_eq_quotientNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) (f : K) (hf : f ∈ P.R) (x : WittVector p O)
    (he : P.η ⟨f, hf⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) x)) :
    P.seminorm f = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ x := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hf, he, hC.2.2.2.2.2.1, hC.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_mul (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f g : K} (hf : f ∈ P.R) (hg : g ∈ P.R) : P.seminorm (f * g) = P.seminorm f * P.seminorm g := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hf, dif_pos hg, dif_pos (P.R.mul_mem hf hg)]
  have : (⟨f * g, P.R.mul_mem hf hg⟩ : P.R) = ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
  rw [this, map_mul, hC.2.2.1]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) : P.seminorm 1 = 1 := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos P.R.one_mem]
  have : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
  rw [this, map_one, ← map_one (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ)), hC.2.2.2.2.2.1, ← map_one (Ideal.Quotient.mk _),
    hC.1]
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ 1 ≤ 1 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
    refine csInf_le ⟨0, ?_⟩ ⟨1, ?_, map_one _⟩
    · rintro _ ⟨c, -, rfl⟩; exact zero_le
    · simp only [Set.mem_ofPred_eq, map_one]
      rw [Ideal.span_insert, Ideal.span_singleton_one, top_sup_eq]; trivial
  have hge : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp P.ξ 1 < 1 := fun h => by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_constantCoeff_lt_one Vp P.dist 1 h
    rw [map_one, map_one] at this
    exact lt_irrefl _ this
  exact_mod_cast le_antisymm hle (not_lt.mp hge)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_prod (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {ι : Type*} (s : Finset ι) (g : ι → K) (hg : ∀ i, g i ∈ P.R) :
    P.seminorm (∏ i ∈ s, g i) = ∏ i ∈ s, P.seminorm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_mul Vp P (hg a) (P.R.prod_mem fun i _ => hg i), ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_pow (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {f : K} (hf : f ∈ P.R) (n : ℕ) : P.seminorm (f ^ n) = P.seminorm f ^ n := by
  induction n with
  | zero => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_one]
  | succ n ih => rw [pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_mul Vp P (P.R.pow_mem hf n) hf, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_eq_one_of_isUnitIn (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) {R : Subalgebra k K} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) {w : K} (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w) : P.seminorm w = 1 :=
  le_antisymm (hc.2 w hw.1).1 (not_lt.mp fun h => ((hc.2 w hw.1).2.mp h) hw)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.sameCenter_of_sameGeometricCenter (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K]
    [Algebra k (WittVector p O)] {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K} {R : Subalgebra k K} (hsg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HasSameGeometricCenter P Q R)
    {S : Type u} [CommRing S] (φ : S →+* K) (hφ : ∀ x, φ x ∈ R) (j j' : S →+* WittVector p O)
    (hP : ∀ x, ∃ h : φ x ∈ P.R, P.η ⟨φ x, h⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j x)))
    (hQ : ∀ x, ∃ h : φ x ∈ Q.R, Q.η ⟨φ x, h⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp Q.ξ) (Ideal.Quotient.mk (Ideal.span {Q.ξ}) (j' x))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' := by
  intro x
  obtain ⟨h1, e1⟩ := hP x
  obtain ⟨h2, e2⟩ := hQ x
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp Q.ξ Q.dist
  have := hsg.2.2 (φ x) h1 h2 (hφ x) (j x) e1.symm
  rw [e2, ← map_sub, ← map_sub, hC.2.2.2.2.2.1, hC.1] at this
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.valuation_constantCoeff_lt_one Vp Q.dist _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.imagePoint_id {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χ j χ j := by
  refine ⟨rfl, ?_⟩
  have : (Ideal.quotEquivOfEq (rfl : Ideal.span {j (χ.C.equation p)} = _)).toRingHom = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp [Ideal.quotEquivOfEq_mk]
  rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Category.comp_id]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ValuationAndQuotientNorm
