import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.DenominatorsOfBlowupSteps
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.OffCenterRegularity
namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.PieceChains
universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_chart_of_isIntegral (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (x : K) (hx : IsIntegral (C.chartAlgebra i) x) : x ∈ C.chartAlgebra i :=
  _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_relIntegralClosure_of_isIntegral (D := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse (C.chartGenerator i)) '' Set.range C.chartGenerator)) (E := C.chartAlgebra i) (fun _ hy => hy) hx

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.chart_le_refinedChart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (l' : Fin (C.jetCount i l)) :
    C.chartAlgebra i ≤ C.thirdChartAlgebra i l l' := fun _ hx => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.subset_normalizedBlowup hx)

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.algebraMap_mem_nonZeroDivisors_of_isUnit (T : Subalgebra A K) (P : Ideal T) [P.IsPrime] {t : K} (htT : t ∈ T) (ht : IsUnit t) :
    algebraMap T (Localization.AtPrime P) ⟨t, htT⟩ ∈ nonZeroDivisors (Localization.AtPrime P) := by
  have hT : (⟨t, htT⟩ : T) ∈ nonZeroDivisors T :=
    mem_nonZeroDivisors_of_injective (f := T.val) Subtype.val_injective ht.mem_nonZeroDivisors
  exact IsLocalization.nonZeroDivisors_le_comap P.primeCompl (Localization.AtPrime P) hT

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.map_eq_span_singleton_of_principal (𝔞 : Ideal A) (X T : Subalgebra A K) (hXT : X ≤ T) (P : Ideal T) [P.IsPrime] {t : K}
    (htX : t ∈ X) (hspan : Submodule.span X (algebraMap A K '' (𝔞 : Set A)) = Submodule.span X {t}) :
    𝔞.map (algebraMap A (Localization.AtPrime P)) =
      Ideal.span {algebraMap T (Localization.AtPrime P) ⟨t, hXT htX⟩} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have hm : algebraMap A K a ∈ Submodule.span X {t} := hspan ▸ Submodule.subset_span ⟨a, ha, rfl⟩
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 hm
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    refine ⟨algebraMap T (Localization.AtPrime P) ⟨y, hXT y.2⟩, ?_⟩
    rw [IsScalarTower.algebraMap_apply A T (Localization.AtPrime P) a, ← map_mul]
    congr 1
    exact Subtype.ext hy
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have ht : t ∈ Submodule.span X (algebraMap A K '' (𝔞 : Set A)) := hspan ▸ Submodule.subset_span rfl
    suffices H : ∀ v ∈ Submodule.span X (algebraMap A K '' (𝔞 : Set A)), ∃ hv : v ∈ T,
        algebraMap T (Localization.AtPrime P) ⟨v, hv⟩ ∈ 𝔞.map (algebraMap A (Localization.AtPrime P)) by
      obtain ⟨_, h⟩ := H t ht
      exact h
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨T.algebraMap_mem a, ?_⟩
      have e : (⟨algebraMap A K a, T.algebraMap_mem a⟩ : T) = algebraMap A T a := rfl
      rw [e, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ ha
    | zero =>
      refine ⟨T.zero_mem, ?_⟩
      have e : (⟨0, T.zero_mem⟩ : T) = 0 := rfl
      rw [e, map_zero]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      obtain ⟨hxT, hx'⟩ := hx
      obtain ⟨hyT, hy'⟩ := hy
      refine ⟨T.add_mem hxT hyT, ?_⟩
      have e : (⟨x + y, T.add_mem hxT hyT⟩ : T) = ⟨x, hxT⟩ + ⟨y, hyT⟩ := rfl
      rw [e, map_add]
      exact Ideal.add_mem _ hx' hy'
    | smul c x _ hx =>
      obtain ⟨hxT, hx'⟩ := hx
      have hcT : (c : K) ∈ T := hXT c.2
      refine ⟨T.mul_mem hcT hxT, ?_⟩
      have e : (⟨c • x, T.mul_mem hcT hxT⟩ : T) = ⟨(c : K), hcT⟩ * ⟨x, hxT⟩ := rfl
      rw [e, map_mul]
      exact Ideal.mul_mem_left _ _ hx'

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_principal_of_not_le (IS : Ideal A) (T : Subalgebra A K) (P : Ideal T) [P.IsPrime] (h : ¬ IS.map (algebraMap A T) ≤ P) :
    ∃ t ∈ nonZeroDivisors (Localization.AtPrime P),
      IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t} := by
  refine ⟨1, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  rw [Ideal.map_le_iff_le_comap] at h
  obtain ⟨s₀, hs₀, hs₀P⟩ := SetLike.not_le_iff_exists.1 h
  rw [Ideal.mem_comap] at hs₀P
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs₀) ?_
  rw [IsScalarTower.algebraMap_apply A T (Localization.AtPrime P) s₀]
  exact IsLocalization.map_units (Localization.AtPrime P) (⟨_, hs₀P⟩ : P.primeCompl)

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.pieceChain_ok_of_regular (𝔞 IS : Ideal A) (𝔈 : Submodule A K) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hunit : ∀ x ∈ nonZeroDivisors K, IsUnit x) (hOKS : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C) (hReg : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularOverCenter IS C)
    (hAP : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts 𝔞 C)
    (hXreg : ∀ i (q : Ideal (C.chartAlgebra i)) [q.IsPrime], ¬ IS.map (algebraMap A (C.chartAlgebra i)) ≤ q →
      IsRegularLocalRing (Localization.AtPrime q)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C := by
  refine ⟨hOKS, ?_⟩
  intro i l l' P _ _
  have c3 := hOKS.2.2.1
  have c4 := hOKS.2.2.2.1
  have c6 := hOKS.2.2.2.2.2.1
  have c7 := hOKS.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : IS.map (algebraMap A (C.thirdChartAlgebra i l l')) ≤ P
    · exact (hReg i l l' P h).1
    · obtain ⟨e₁, he₁⟩ := c6
      obtain ⟨e₂, he₂⟩ := c7
      exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isRegularLocalRing_off_center IS (C.chartAlgebra i) (C.secondChartAlgebra i l) (C.thirdChartAlgebra i l l') (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.mem_chart_of_isIntegral C i) (hXreg i) (C.centerGenerator i) l rfl
        (fun m => (c3 i m).1) (hunit _ (c3 i l).2) ⟨e₁, he₁ i⟩ (C.jetGenerator i l) l' rfl (fun m => (c4 i l m).1)
        (hunit _ (c4 i l l').2) ⟨e₂, fun s hs => he₂ i l s hs⟩ P h
  · obtain ⟨t, htX, htu, hspan⟩ := hAP i
    exact ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.algebraMap_mem_nonZeroDivisors_of_isUnit (C.thirdChartAlgebra i l l') P (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.chart_le_refinedChart C i l l' htX) htu,
      _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.map_eq_span_singleton_of_principal 𝔞 (C.chartAlgebra i) (C.thirdChartAlgebra i l l') (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.chart_le_refinedChart C i l l') P htX hspan⟩
  · by_cases h : IS.map (algebraMap A (C.thirdChartAlgebra i l l')) ≤ P
    · exact (hReg i l l' P h).2
    · exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_principal_of_not_le IS (C.thirdChartAlgebra i l l') P h

end

end Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.PieceChains
