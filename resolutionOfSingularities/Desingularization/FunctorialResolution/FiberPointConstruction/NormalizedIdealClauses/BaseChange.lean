import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ShiftedSets
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SmoothMaps
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.SmoothPairIndependence.ChartBaseChange
import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
namespace Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.BaseChange
universe u

open TensorProduct

section

open AddMonoidAlgebra

noncomputable section

section

variable (k : Type u) [Field k] [PerfectField k] {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K]
  [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [Algebra.FiniteType k A] [Algebra.Smooth A B]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.span_map_normalizedSet (l : ℕ)
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (φK : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (hFG : Q.bigradedAlgebra.FG) (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φK Q QB)
    (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1))
    (hcB : φK c ∈ QB.piece (0 + 1, 0)) (hc'B : φK c' ∈ QB.piece (0, 0 + 1)) (hu : IsUnit (c * c')) :
    Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet QB (φK c) (φK c'))) (φK '' _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc') =
      Submodule.span (Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet QB (φK c) (φK c')))
        (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k QB l (φK c) (φK c') hcB hc'B) := by
  classical
  have hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a) := fun a => RingHom.congr_fun hbc.1 a
  have hΦex := hbc.2.2
  have hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun ν x hx =>
    hΦex.elim fun Φ hΦ => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  set ψ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartBaseChange Q QB φK hα hM hc hc' hcB hc'B rfl rfl with hψ
  have hmap : Ideal.map ψ (_root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc') = _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.blowupCenterIdealShift k QB l hcB hc'B :=
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.map_normalizedChartIdeal_of_smooth k l hfree hrank φK Q QB hFG hbc hc hc' hcB hc'B ψ
      (fun ν x hx hxB => _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartBaseChange_el Q QB φK hα hM hc hc' hcB hc'B rfl rfl hx hxB)
      (fun a => _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartBaseChange_algebraMap_base Q QB φK hα hM hc hc' hcB hc'B rfl rfl a)
  have huB : IsUnit (φK c * φK c') := by rw [← map_mul]; exact hu.map φK
  have hinvφ : φK (Ring.inverse (c * c')) = Ring.inverse (φK c * φK c') := by
    rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_ringInverse_of_isUnit φK hu, map_mul]
  set RY := Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet QB (φK c) (φK c')) with hRY
  set θ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartEval QB hcB hc'B huB with hθ
  have hθform : ∀ {j : ℕ} {y : KB} (hy : y ∈ QB.piece (j, j)),
      θ (algebraMap QB.bigradedAlgebra (QB.Chart hcB hc'B) (QB.generator hy) *
        IsLocalization.Away.invSelf (S := QB.Chart hcB hc'B) (QB.generator hcB * QB.generator hc'B) ^ j) =
        y * Ring.inverse (φK c * φK c') ^ j := by
    intro j y hy
    rw [hθ, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartEval_form]
  have hfwd : φK '' _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc' ⊆ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k QB l (φK c) (φK c') hcB hc'B := by
    rintro _ ⟨z, ⟨j, x, hx, rfl, hmem⟩, rfl⟩
    refine ⟨j, φK x, hM _ _ hx, by rw [map_mul, map_pow, hinvφ], ?_⟩
    rw [← hmap, ← _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartBaseChange_form Q QB φK hα hM hc hc' hcB hc'B rfl rfl hx]
    exact Ideal.mem_map_of_mem ψ hmem
  refine le_antisymm (Submodule.span_mono hfwd) (Submodule.span_le.mpr ?_)
  rintro w ⟨j, y, hy, rfl, hmem⟩
  let G : Set (QB.Chart hcB hc'B) := {g | ∃ (i : ℕ) (x : K) (hx : x ∈ Q.piece (i, i)),
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ i ∈
      _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc' ∧
    g = algebraMap QB.bigradedAlgebra (QB.Chart hcB hc'B) (QB.generator (hM _ _ hx)) *
      IsLocalization.Away.invSelf (S := QB.Chart hcB hc'B) (QB.generator hcB * QB.generator hc'B) ^ i}
  have hstep1 : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.blowupCenterIdealShift k QB l hcB hc'B ≤ Ideal.span G := by
    rw [← hmap, ← _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_comap_blowupCenterIdeal k Q hc hc' hFG (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring Q hc hc').subtype
      (fun z hz => by obtain ⟨i, x, hx, rfl⟩ := hz; exact ⟨⟨_, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.form_mem_degreeZeroSubring Q hc hc' hx⟩, rfl⟩), Ideal.map_map]
    rw [Ideal.map_le_iff_le_comap]
    intro d hd
    rw [Ideal.mem_comap] at hd ⊢
    apply Ideal.subset_span
    obtain ⟨i, x, hx, e⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.exists_eq_of_chartCoaction_degree_zero Q hc hc' (d : Q.Chart hc hc') d.2
    refine ⟨i, x, hx, ?_, ?_⟩
    · rw [← e]; exact hd
    · show ψ (d : Q.Chart hc hc') = _
      rw [e, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartBaseChange_form Q QB φK hα hM hc hc' hcB hc'B rfl rfl hx (hM _ _ hx)]
  set ρB := (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring QB hcB hc'B).subtype with hρB
  set S₀ : Set (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring QB hcB hc'B) := ρB ⁻¹' G with hS₀
  have hGsub : G ⊆ Set.range ρB := by
    rintro _ ⟨i, x, hx, -, rfl⟩
    exact ⟨⟨_, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.form_mem_degreeZeroSubring QB hcB hc'B (hM _ _ hx)⟩, rfl⟩
  have himS : ρB '' S₀ = G := Set.image_preimage_eq_of_subset hGsub
  have hdesc := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.comap_span_image_of_coact (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_isTorusCoaction QB hcB hc'B) ρB Subtype.val_injective
    (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring_range_iff QB hcB hc'B) S₀
  rw [himS] at hdesc
  set τ : QB.Chart hcB hc'B := algebraMap QB.bigradedAlgebra (QB.Chart hcB hc'B) (QB.generator hy) *
    IsLocalization.Away.invSelf (S := QB.Chart hcB hc'B) (QB.generator hcB * QB.generator hc'B) ^ j with hτ
  have hτD : τ ∈ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring QB hcB hc'B := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.form_mem_degreeZeroSubring QB hcB hc'B hy
  have hτspan : (⟨τ, hτD⟩ : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring QB hcB hc'B) ∈ Ideal.span S₀ := by
    rw [← hdesc, Ideal.mem_comap]
    exact hstep1 hmem
  have hD0RY : ∀ d : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring QB hcB hc'B, θ (d : QB.Chart hcB hc'B) ∈ RY := by
    intro d
    obtain ⟨i, x, hx, e⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.exists_eq_of_chartCoaction_degree_zero QB hcB hc'B (d : QB.Chart hcB hc'B) d.2
    rw [e, hθform hx]
    exact Algebra.subset_adjoin ⟨i, x, hx, rfl⟩
  have hstep3 : ∀ d ∈ Ideal.span S₀, θ (d : QB.Chart hcB hc'B) ∈
      Submodule.span RY (φK '' _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc') := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨i, x, hx, hin, e⟩ := hd
      have e' : (d : QB.Chart hcB hc'B) = _ := e
      rw [e', hθform (hM _ _ hx)]
      refine Submodule.subset_span ⟨x * Ring.inverse (c * c') ^ i, ⟨i, x, hx, rfl, hin⟩, ?_⟩
      rw [map_mul, map_pow, hinvφ]
    | zero => rw [ZeroMemClass.coe_zero, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [AddMemClass.coe_add, RingHom.map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have e : ((a • x : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.degreeZeroSubring QB hcB hc'B) : QB.Chart hcB hc'B) = (a : QB.Chart hcB hc'B) * x := rfl
      rw [e, map_mul]
      have := Submodule.smul_mem _ (⟨θ (a : QB.Chart hcB hc'B), hD0RY a⟩ : RY) hx
      exact this
  have hfin := hstep3 _ hτspan
  have hw : θ τ = y * Ring.inverse (φK c * φK c') ^ j := hθform hy
  rw [← hw]
  exact hfin

omit [PerfectField k] [Algebra k A] [Algebra k B] [IsScalarTower k A B] [Algebra.FiniteType k A]
  [Algebra.Smooth A B] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.adjoin_ratioSet_baseChange (φK : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φK Q QB)
    (c c' : K) (hu : IsUnit (c * c')) :
    Algebra.adjoin B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet QB (φK c) (φK c')) = Algebra.adjoin B (φK '' _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c') := by
  classical
  have hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a) := fun a => RingHom.congr_fun hbc.1 a
  obtain ⟨Φ, hΦ⟩ := hbc.2.2
  have hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun ν x hx => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  have hinvφ : φK (Ring.inverse (c * c')) = Ring.inverse (φK c * φK c') := by
    rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_ringInverse_of_isUnit φK hu, map_mul]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨j, y, hy, rfl⟩
    have hspan := _root_.Desingularization.FunctorialResolution.GoodSetups.mem_span_image_of_isBaseChangeData φK hα QB hM Φ hΦ hy
    clear hy
    induction hspan using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      refine Algebra.subset_adjoin ⟨x * Ring.inverse (c * c') ^ j, ⟨j, x, hx, rfl⟩, ?_⟩
      rw [map_mul, map_pow, hinvφ]
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul b x _ hx =>
      rw [Algebra.smul_def, mul_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ b) hx
  · rintro _ ⟨z, ⟨j, x, hx, rfl⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨j, φK x, hM _ _ hx, ?_⟩
    rw [map_mul, map_pow, hinvφ]

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.BaseChange
