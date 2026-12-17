import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallAtPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isAlgebraicOn_of_isLogChart (hBA : CarrierOfBall vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} {π : IdealSheaf vk K} {Ay : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hLC : LogCharts.IsLogChart π Ay e Q y W a₀) (hvars : IsPureTranscendentalGeneratedBy i ![T]) {p : LocalPresentation vk K'}
    {eb : Fin p.N ≃ (Fin r ⊕ Fin c ⊕ Fin d)} (hball : IsBallTranslation i (logCoords e y W) (logCoordIsMonomial r c d) T p eb)
    (hε : ∀ a, p.ε a = logCoordIsMonomial r c d (eb a)) {A' : Subalgebra vk.integer K'} (hA' : GlobalPrincipalization.IsAffineChart A') (hle : Ay.map (i.restrictScalars vk.integer) ≤ A')
    (hT : T ∈ A') (hkeep : MapsCoeffsInto p.τ A') : p.IsAlgebraicOn A' := by
  obtain ⟨h0, hEt⟩ := hLC.2.2.1
  have hinj : Function.Injective i := i.toRingHom.injective
  have hPle : (LogCharts.monoidTermAlgebra e Q y W).map (i.restrictScalars vk.integer) ≤ Ay.map (i.restrictScalars vk.integer) := Subalgebra.map_mono h0
  have hTp : p.T = T := hball.1
  have hFU0 : (Subalgebra.inclusion h0).toRingHom.FormallyUnramified := by
    unfold RingHom.FormallyUnramified LogCharts.IsEtaleInclusion at *
    have := hEt
    infer_instance
  have hFT0 : (Subalgebra.inclusion h0).toRingHom.FiniteType := by
    unfold RingHom.FiniteType LogCharts.IsEtaleInclusion at *
    have := hEt
    infer_instance
  set φP := Subalgebra.equivMapOfInjective (LogCharts.monoidTermAlgebra e Q y W) (i.restrictScalars vk.integer) hinj
  set φA := Subalgebra.equivMapOfInjective Ay (i.restrictScalars vk.integer) hinj
  have key : (Subalgebra.inclusion hPle).toRingHom =
      (φA.toRingHom).comp ((Subalgebra.inclusion h0).toRingHom.comp φP.symm.toRingHom) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    obtain ⟨q, rfl⟩ := φP.surjective x
    simp [φP, φA]
    rfl
  refine hBA ((LogCharts.monoidTermAlgebra e Q y W).map (i.restrictScalars vk.integer)) (Ay.map (i.restrictScalars vk.integer)) A' hPle p (fun a => i (logCoords e y W (eb a))) ![T] hA' hle
    (hTp ▸ hT) hkeep ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; rw [hε a, hTp]; exact hball.2 a
  · intro b
    have hb : (![T] : Fin 1 → K') b = T := by fin_cases b; rfl
    rw [hb]; have := p.expansion_radius; rwa [hTp] at this
  · rw [eq_top_iff, ← hvars.2, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hLC.1.2.1 x
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Or.inl ((apply_mem_map_iff i).2 ha)))
        (IntermediateField.subset_adjoin _ _ (Or.inl ((apply_mem_map_iff i).2 hb)))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)
  · have hP : LogCharts.monoidTermAlgebra e Q y W = Algebra.adjoin vk.integer
        ({f | ∃ q ∈ Q, q.1 ≠ 0 ∧ f = monomialTerm e q} ∪ Set.range y ∪ Set.range W) := by
      refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
      · rintro _ ((⟨q, hq, rfl⟩ | hy) | hW)
        · by_cases hq0 : q.1 = 0
          · have : monomialTerm e q = 0 := by simp [monomialTerm, hq0]
            rw [this]; exact Subalgebra.zero_mem _
          · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, hq0, rfl⟩))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr hy))
        · exact Algebra.subset_adjoin (Or.inr hW)
      · rintro _ ((⟨q, hq, -, rfl⟩ | hy) | hW)
        · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hW
    refine ⟨i '' ({f | ∃ q ∈ Q, q.1 ≠ 0 ∧ f = monomialTerm e q} ∪ Set.range y ∪ Set.range W), by rw [hP, AlgHom.map_adjoin]; rfl, ?_⟩
    rintro _ ⟨f, ((⟨q, -, hq0, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
    · right
      obtain ⟨c0, a⟩ := q
      refine ⟨c0, fun j => Sum.elim a (fun _ => (0 : ℤ)) (eb j), hq0, fun j hj => ?_, ?_⟩
      · rw [hε j] at hj
        rcases h : eb j with t | t
        · rw [h] at hj; simp [logCoordIsMonomial] at hj
        · simp [h]
      · have := Equiv.prod_comp eb (fun s => i (logCoords e y W s) ^ Sum.elim a (fun _ => (0 : ℤ)) s)
        rw [this, Fintype.prod_sum_type]
        simp [logCoords, monomialTerm, map_prod, map_zpow₀]
    · left; exact ⟨eb.symm (Sum.inr (Sum.inl j)), by rw [hε]; simp [logCoordIsMonomial], by simp [logCoords]⟩
    · left; exact ⟨eb.symm (Sum.inr (Sum.inr j)), by rw [hε]; simp [logCoordIsMonomial], by simp [logCoords]⟩
  · intro j hj
    rw [hε j] at hj
    rcases h : eb j with t | t
    · simp [logCoords]
    · rw [h] at hj; simp [logCoordIsMonomial] at hj
  · rw [key]
    exact RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.comp
      (RingHom.FormallyUnramified.of_surjective φP.symm.surjective) hFU0)
      (RingHom.FormallyUnramified.of_surjective φA.surjective)
  · rw [key]
    exact (RingHom.FiniteType.of_surjective _ φA.surjective).comp
      (hFT0.comp (RingHom.FiniteType.of_surjective _ φP.symm.surjective))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily
