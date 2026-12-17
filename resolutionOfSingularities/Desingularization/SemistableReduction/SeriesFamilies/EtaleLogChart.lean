import Desingularization.SemistableReduction.SeriesFamilies.LocallyBallSpaces
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem isAlgebraicOn_of_isEtaleLogChart (hBA : CarrierOfBall k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} {π : Desingularization.LogRegularModels.IdealSheaf k K} {Ay : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : LogCharts.IsEtaleLogChart π Ay e Q y W a₀) (hvars : IsPureTranscendentalBasis i ![T]) {p : LocalPresentation k K'}
    {eb : Fin p.N ≃ (Fin r ⊕ Fin c ⊕ Fin d)} (hball : IsBallTranslation i (logChartCoords e y W) (logChartFlags r c d) T p eb)
    (hε : ∀ a, p.ε a = logChartFlags r c d (eb a)) {A' : Subalgebra k K'} (hA' : Desingularization.LogRegularModels.IsAffineChart A') (hle : Ay.map i ≤ A')
    (hT : T ∈ A') (hkeep : PreservesCoeffs p.τ A') : p.IsAlgebraicOn A' := by
  obtain ⟨h0, hEt⟩ := hLC.2.2.2.2.1
  have hinj : Function.Injective i := i.toRingHom.injective
  have hPle : (LogCharts.monomialSubalgebra e Q y W).map i ≤ Ay.map i := Subalgebra.map_mono h0
  have hTp : p.T = T := hball.1
  have hFU0 : (Subalgebra.inclusion h0).toRingHom.FormallyUnramified := by
    unfold RingHom.FormallyUnramified LogCharts.IsEtaleInclusion at *
    have := hEt
    infer_instance
  have hFT0 : (Subalgebra.inclusion h0).toRingHom.FiniteType := by
    unfold RingHom.FiniteType LogCharts.IsEtaleInclusion at *
    have := hEt
    infer_instance
  set φP := Subalgebra.equivMapOfInjective (LogCharts.monomialSubalgebra e Q y W) i hinj
  set φA := Subalgebra.equivMapOfInjective Ay i hinj
  have key : (Subalgebra.inclusion hPle).toRingHom =
      (φA.toRingHom).comp ((Subalgebra.inclusion h0).toRingHom.comp φP.symm.toRingHom) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    obtain ⟨q, rfl⟩ := φP.surjective x
    simp [φP, φA]
  refine hBA ((LogCharts.monomialSubalgebra e Q y W).map i) (Ay.map i) A' hPle p (fun a => i (logChartCoords e y W (eb a))) ![T] hA' hle
    (hTp ▸ hT) hkeep ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a
    rw [hε a, hTp]
    exact hball.2 a
  · intro b
    have hb : (![T] : Fin 1 → K') b = T := by fin_cases b; rfl
    rw [hb]
    have := p.expand_radius
    rwa [hTp] at this
  · rw [eq_top_iff, ← hvars.2, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hLC.1.2.1 x
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl ((map_mem_map_iff i).2 ha)))
        (IntermediateField.subset_adjoin _ _ (Or.inl ((map_mem_map_iff i).2 hb)))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)
  · refine ⟨i '' ({f | ∃ a ∈ Q, f = LogCharts.laurentMonomial e a} ∪ Set.range y ∪ Set.range W),
      by rw [LogCharts.monomialSubalgebra, AlgHom.map_adjoin], ?_⟩
    rintro _ ⟨f, ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
    · right
      refine ⟨fun j => Sum.elim a (fun _ => (0 : ℤ)) (eb j), fun j hj => ?_, ?_⟩
      · rw [hε j] at hj
        rcases h : eb j with t | t
        · rw [h] at hj
          simp [logChartFlags] at hj
        · simp [h]
      · have := Equiv.prod_comp eb (fun s => i (logChartCoords e y W s) ^ Sum.elim a (fun _ => (0 : ℤ)) s)
        rw [this, Fintype.prod_sum_type]
        simp [logChartCoords, LogCharts.laurentMonomial, map_prod, map_zpow₀]
    · left
      exact ⟨eb.symm (Sum.inr (Sum.inl j)), by rw [hε]; simp [logChartFlags], by simp [logChartCoords]⟩
    · left
      exact ⟨eb.symm (Sum.inr (Sum.inr j)), by rw [hε]; simp [logChartFlags], by simp [logChartCoords]⟩
  · intro j hj
    rw [hε j] at hj
    rcases h : eb j with t | t
    · simp [logChartCoords]
    · rw [h] at hj
      simp [logChartFlags] at hj
  · rw [key]
    exact RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.comp
      (RingHom.FormallyUnramified.of_surjective φP.symm.surjective) hFU0)
      (RingHom.FormallyUnramified.of_surjective φA.surjective)
  · rw [key]
    exact (RingHom.FiniteType.of_surjective _ φA.surjective).comp
      (hFT0.comp (RingHom.FiniteType.of_surjective _ φP.symm.surjective))
end Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
