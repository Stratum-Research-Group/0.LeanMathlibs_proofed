import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ChartMaps
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] (φ : S' →+* S'')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') : Prop :=
  C''.xs = C'.xs ∧ C''.α = C'.α ∧ (∀ i, C''.coord i = φ (C'.coord i)) ∧ C''.g = φ C'.g

variable {φ} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S''}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') :=
  ⟨h.1, h.2.1, fun i => h.2.2.1 i, (map_zero φ).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.logFactor_eq_map (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') (i : Fin n) : C''.logCoordOrOne i = φ (C'.logCoordOrOne i) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [h.1]; split_ifs
  · exact h.2.2.1 i
  · exact (map_one φ).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') (e : Fin n → ℕ) : ∏ l, C''.coord l ^ e l = φ (∏ l, C'.coord l ^ e l) := by
  simp only [map_prod, map_pow, h.2.2.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') : C''.equation p = φ (C'.equation p) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
  rw [map_sub, map_mul, map_natCast, ← h.2.2.2, h.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') {j' : S'' →+* WittVector p O} {τ' : Fin n → O}
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C'' j' τ') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' (j'.comp φ) τ' := by
  obtain ⟨h1, h2, h3⟩ := hl
  rw [h.2.1] at h2 h3
  refine ⟨fun i hi => ?_, h2, h3⟩
  obtain ⟨w, hw, he⟩ := h1 i (h.1 ▸ hi)
  exact ⟨w, hw, by rw [RingHom.comp_apply, ← h.2.2.1]; exact he⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPowerSeriesExtension_comp (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') {j' : S'' →+* WittVector p O}
    {J' : S'' →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C'' j' J') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' (j'.comp φ) (J'.comp φ) :=
  ⟨fun s => hg.1 (φ s), fun i => by
    simp only [RingHom.comp_apply]; rw [← h.2.2.1, hg.2 i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.logFactor_eq_map h]⟩

end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.kaehlerD_map_eq_sum {S' S'' : Type u} [CommRing S'] [CommRing S''] (φ : S' →+* S'') {n : ℕ} (x : S') (y : Fin n → S')
    (M : Matrix (Fin n) (Fin n) S') (i : Fin n)
    (h : KaehlerDifferential.D ℤ S' x = ∑ k, M i k • KaehlerDifferential.D ℤ S' (y k)) :
    KaehlerDifferential.D ℤ S'' (φ x) = ∑ k, (M.map φ) i k • KaehlerDifferential.D ℤ S'' (φ (y k)) := by
  let _ := φ.toAlgebra
  have hm := congrArg (KaehlerDifferential.map ℤ ℤ S' S'') h
  rw [KaehlerDifferential.map_D, map_sum] at hm
  rw [show φ x = algebraMap S' S'' x from rfl, hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, Matrix.map_apply,
    show φ (M i k) = algebraMap S' S'' (M i k) from rfl, algebraMap_smul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.firstDescentCondition_localization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (Rb : Subalgebra kb Kb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (Del : S') (μ : Fin D.n → ℕ)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C' L Lb A' σ' z δ f₀ Del μ)
    {S'' : Type u} [CommRing S''] (φ : S' →+* S'') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'') (L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'')
    (Lb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'')) (A'' : Subalgebra kb Kb) (σ'' : S'' →+* A'')
    (z'' : Ideal S'') (hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'') (hΦ : L''.Φ = φ.comp L.Φ)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentationAtBoundary D Tb Rb C'' L'' Lb'' A'' σ'' z'' δ f₀) (hz : ∀ s, φ s ∈ z'' ↔ s ∈ z) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C'' L'' Lb'' A'' σ'' z'' δ f₀ (φ Del) μ := by
  obtain ⟨hP0, hJ, ⟨M, hM1, hM2⟩, ⟨a, b, ha, hb, hab⟩, hμ, hν, hN⟩ := hS
  have hΦb : Lb''.Φ = φ.comp Lb.Φ := by rw [← hP.1.1, hΦ, hP0.1.1]
  refine ⟨hP, ?_, ⟨M.map φ, fun i => ?_, ?_⟩, ⟨φ a, φ b, fun h => ha ((hz a).1 h),
    fun h => hb ((hz b).1 h), ?_⟩, hrel.1 ▸ hμ, ?_, ?_⟩
  · intro C₁ C₁' L₁ hc j' τ' J' E hl hg hE hEq
    rcases hc with ⟨rfl, rfl, hL⟩ | ⟨rfl, rfl, hL⟩
    · cases eq_of_heq hL
      refine hJ D.C C' L (Or.inl ⟨rfl, rfl, HEq.rfl⟩) (j'.comp φ) τ' (J'.comp φ) E (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp V hrel hl)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPowerSeriesExtension_comp hrel hg) hE fun i => ?_
      have := hEq i
      rw [hΦ] at this
      exact this
    · cases eq_of_heq hL
      refine hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb (Or.inr ⟨rfl, rfl, HEq.rfl⟩) (j'.comp φ) τ' (J'.comp φ) E
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel) hl) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPowerSeriesExtension_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel) hg) hE fun i => ?_
      have := hEq i
      rw [hΦb] at this
      exact this
  · rw [hΦ, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.kaehlerD_map_eq_sum φ _ _ M i (hM1 i)]
    simp only [hrel.2.2.1]
  · rw [show (M.map φ).det = φ M.det from (RingHom.map_det φ M).symm, hΦ]
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.logFactor_eq_map hrel, ← map_prod, ← map_mul, hM2]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map hrel, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map hrel, ← map_mul, ← map_mul, ← map_sub]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hab
    exact Ideal.mem_span_singleton.2 ⟨φ c, by rw [hc, map_mul]⟩
  · obtain ⟨ν, h1, h2⟩ := hν
    exact ⟨ν, fun l => by rw [hrel.2.1]; exact h1 l, fun l hl => h2 l (hrel.1 ▸ hl)⟩
  · intro C₁' hc j' τ' hl hd
    rcases hc with rfl | rfl
    · have h := hN C' (Or.inl rfl) (j'.comp φ) τ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp V hrel hl) (by
        rw [RingHom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map hrel]; exact hd)
      simp only [RingHom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map hrel, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map hrel] at h
      rw [hrel.2.1]; exact h
    · have h := hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (Or.inr rfl) (j'.comp φ) τ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel) hl) (by
        rw [RingHom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel)]; exact hd)
      simp only [RingHom.comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel), ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel)] at h
      rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'').α = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α from hrel.2.1]; exact h
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ChartMaps
