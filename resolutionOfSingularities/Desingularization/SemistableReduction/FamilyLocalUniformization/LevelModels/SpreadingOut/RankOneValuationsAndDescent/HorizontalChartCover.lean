import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GoodChartOverValuationRing
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_finset_isHorizontalChart_away_cover {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {j : ℕ}
    (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) (hπ : ∀ R ∈ F.X, F.π R = Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)
    {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ F.X) :
    ∃ Γ : Finset K, (∀ s ∈ Γ, ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) c d y W) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ s ∈ Γ, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) := by
  classical
  have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  let πA : A := ⟨algebraMap g.Eb K g.π, Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one A g.π_lt.le⟩
  let Γ₀ : Set A := {s | ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A (s : K)) c d y W}
  have hAle : ∀ P : Ideal A, A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P := fun P x hx => Algebra.subset_adjoin (Or.inl hx)
  have hN : ∃ N : ℕ, πA ^ N ∈ Ideal.span Γ₀ := by
    by_contra hcon
    have hdis : Disjoint ((Ideal.span Γ₀ : Ideal A) : Set A) (Submonoid.powers πA : Set A) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨N, rfl⟩
      exact hcon ⟨N, hx⟩
    obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hπP : πA ∉ P := fun h => Set.disjoint_left.1 hPd h (Submonoid.mem_powers πA)
    have hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := ⟨P, hP, rfl⟩
    have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) (algebraMap g.Eb K g.π) := ⟨hAle P πA.2, hπ0, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hπP⟩
    have h1 : (1 : K) ∈ F.π (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A P) := by
      rw [hπ _ (hsub hR)]
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hU.2.2⟩, ?_⟩
      show (algebraMap g.Eb K g.π)⁻¹ * algebraMap g.Eb K g.π = 1
      exact inv_mul_cancel₀ hπ0
    obtain ⟨s, hs, hUs, hch⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isHorizontalChart_away_of_isUnitIn_uniformizer hGC hA hR (fun R' hR' => hπ R' (hsub hR')) (F.reg _ (hsub hR) h1) hU
    have hsP : (⟨s, hs⟩ : A) ∈ P := hle (Ideal.subset_span hch)
    exact (Desingularization.SemistableReduction.LevelSubrings.mem_nonunitsIn_localizationAt_of_mul_eq hP hUs.1 (a := ⟨s, hs⟩) (b := 1) (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) hsP (by simp)).2 hUs
  obtain ⟨N, hN⟩ := hN
  obtain ⟨T, hTΓ, hMemSpanFinite⟩ := Submodule.mem_span_finite_of_mem_span hN
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    exact hTΓ hs'
  · rintro _ ⟨P, hP, rfl⟩ hV
    have hπP : πA ∉ P := by
      intro h
      exact hV (Desingularization.SemistableReduction.LevelSubrings.mem_nonunitsIn_localizationAt_of_mul_eq hP (hAle P πA.2) (a := πA) (b := 1) (fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)) h (by simp [πA]))
    have hex : ∃ s ∈ T, s ∉ P := by
      by_contra hcon
      push Not at hcon
      have : Submodule.span A (T : Set A) ≤ P := Submodule.span_le.2 fun s hs => hcon s hs
      exact hπP (hP.mem_of_pow_mem N (this hMemSpanFinite))
    obtain ⟨s, hsT, hsP⟩ := hex
    have hs0 : (s : K) ≠ 0 := by
      intro h0
      exact hsP (by rw [show s = 0 from Subtype.ext h0]; exact P.zero_mem)
    refine ⟨s, Finset.mem_image_of_mem _ hsT, ?_⟩
    rw [((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).away_chart hA s.2 hs0).2]
    exact ⟨⟨P, hP, rfl⟩, hAle P s.2, hs0, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal hsP⟩

theorem horizontalChartsCoverHorizontalPoints : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalChartsCoverHorizontalPoints.{u} := by
  classical
  intro kk _ _ g K _ _ j F hGC hπ
  obtain ⟨s₀, hfin, _, hch, hcov⟩ := F.var.1
  have hsub : ∀ A ∈ s₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ F.X := fun A hA => by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have h1 : ∀ A : Subalgebra g.vE.integer K, ∃ Γ : Finset K, A ∈ s₀ →
      ((∀ s ∈ Γ, ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s) c d y W) ∧
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → ∃ s ∈ Γ, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A s)) := by
    intro A
    by_cases hA : A ∈ s₀
    · obtain ⟨Γ, hΓ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finset_isHorizontalChart_away_cover F hGC hπ (hch A hA) (hsub A hA)
      exact ⟨Γ, fun _ => hΓ⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose Γ hΓ using h1
  let I : Finset (Subalgebra g.vE.integer K × K) := hfin.toFinset.biUnion fun A => (Γ A).image fun s => (A, s)
  have hI : ∀ q ∈ I, q.1 ∈ s₀ ∧ q.2 ∈ Γ q.1 := by
    intro q hq
    obtain ⟨A, hA, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hfin.mem_toFinset.1 hA, hs⟩
  let e := I.equivFin
  have h2 : ∀ k : Fin I.card, ∃ (c d : ℕ) (y : Fin c → K) (W : Fin d → K),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsHorizontalChart (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (e.symm k).1.1 (e.symm k).1.2) c d y W := fun k =>
    (hΓ _ (hI _ (e.symm k).2).1).1 _ (hI _ (e.symm k).2).2
  choose c d y W hW using h2
  refine ⟨I.card, fun k => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (e.symm k).1.1 (e.symm k).1.2, c, d, y, W, hW, ?_⟩
  intro R hR hV
  rw [hcov] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  obtain ⟨s, hs, hRs⟩ := (hΓ A hA).2 R hRA hV
  have hq : (A, s) ∈ I := Finset.mem_biUnion.2 ⟨A, hfin.mem_toFinset.2 hA, Finset.mem_image_of_mem _ hs⟩
  refine ⟨e ⟨(A, s), hq⟩, ?_⟩
  show R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (e.symm (e ⟨(A, s), hq⟩)).1.1 (e.symm (e ⟨(A, s), hq⟩)).1.2)
  rw [e.symm_apply_apply]
  exact hRs

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
