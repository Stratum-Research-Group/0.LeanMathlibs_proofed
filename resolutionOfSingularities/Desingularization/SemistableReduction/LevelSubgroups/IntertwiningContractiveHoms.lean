import Desingularization.SemistableReduction.LevelSubgroups.FiniteSumSubring
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma norm_sub_baseCoords_lt_one (x : U.AA →+* P) (hx : IsBoundedCloseToInclusion U.K' U.AA x) (l : Fin j) :
    ‖x (inclAffine U (U.u l)) - ((U.u l : U.K') : P)‖ < 1 := by
  obtain ⟨cx, hcx, hx2⟩ := hx.2
  refine lt_of_le_of_lt (hx2 _ (U.u l).2) ?_
  calc cx * ‖((U.u l : U.K') : P)‖ ≤ max cx 0 * ‖((U.u l : U.K') : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max cx 0 * 1 := mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U l) (le_max_right _ _)
    _ < 1 := by rw [mul_one]; exact max_lt hcx zero_lt_one

theorem exists_contractive_homs_intertwining [CompleteSpace P] (hUU : Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hiso : IsIsometryFixing (η.fieldRange : Set P) h) (hact : U.IsInducedAction h H σ)
    (x : U.AA →+* P) (hx : IsBoundedCloseToInclusion U.K' U.AA x) :
    ∃ (Φ EV : U.OO →+* P), (∀ f, ‖Φ f‖ ≤ ‖f‖) ∧ (∀ f, ‖EV f‖ ≤ ‖f‖) ∧ (∀ f, Φ (H f) = h (EV f)) ∧
      (∀ c, EV (U.jO c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => x (inclAffine U (U.u l)) - U.u l) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      (∀ y, EV (U.jA y) = x y) ∧ IsContractive (O := U.O) (Φ.comp U.jO) := by
  set e : Fin j → P := fun l => x (inclAffine U (U.u l)) - U.u l with he_def
  have he : ∀ l, ‖e l‖ < 1 := norm_sub_baseCoords_lt_one U x hx
  obtain ⟨cx, hcx, hx2⟩ := hx.2
  have htay := evalHom_taylor U hUU x hcx hx.1 (fun y hy => hx2 y hy) e (fun l => rfl) he
  have hb := norm_sum_map_mul_le_norm_sum_embedding U (evalHom U e he) (isContractive_evalHom U e he) x hx.1 htay
  obtain ⟨EV, hEV1, hEV2, hEV3⟩ := exists_contractive_ringHom_ambientRing (U := U) hb
  set Φ : U.OO →+* P := (h : P →+* P).comp (EV.comp (H.symm : U.OO →+* U.OO)) with hΦ
  have hΦapp : ∀ f, Φ f = h (EV (H.symm f)) := fun f => rfl
  have hΦ1 : ∀ f, ‖Φ f‖ ≤ ‖f‖ := fun f => by
    rw [hΦapp, hiso.1]
    refine (hEV1 _).trans (le_of_eq ?_)
    have := hact.1 (H.symm f)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨Φ, EV, hΦ1, hEV1, fun f => by rw [hΦapp, RingEquiv.symm_apply_apply], hEV2, hEV3, ?_, ?_⟩
  · intro f
    simp only [RingHom.comp_apply]
    exact (hΦ1 _).trans (norm_seriesEmbedding U f).le
  · intro b
    simp only [RingHom.comp_apply]
    have hH : H (U.jO (algebraMap P U.O (h.symm b))) = U.jO (algebraMap P U.O b) := by
      apply hact.2.2.2.2
      simp only [Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_C, subst_C]
      congr 1
      exact (AlgEquiv.apply_symm_apply h b).symm
    rw [hΦapp, ← hH, RingEquiv.symm_apply_apply, hEV2, (isContractive_evalHom U e he).2,
      AlgEquiv.apply_symm_apply]
end

end Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
