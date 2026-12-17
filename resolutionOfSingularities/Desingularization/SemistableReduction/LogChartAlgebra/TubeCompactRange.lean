import Desingularization.SemistableReduction.LogChartAlgebra.CompactCenteredOnChart
namespace Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_compact_normalizedSeminorms_range_eq_tube (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K}
    {A : Subalgebra k K} (hM : F.IsNormalizedBlowupModel W) (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAW : Desingularization.LogRegularModels.spec A ⊆ W) :
    ∃ S : Set K, IsCompact (normalizedSeminorms A S) ∧
      @Continuous (normalizedSeminorms A S) (Desingularization.LogRegularModels.SeminormPoint k K) _ F.normTopology (fun v => toPoint v.2.1) ∧
      Set.range (fun v : normalizedSeminorms A S => toPoint v.2.1) = F.link ∩ F.tube (Desingularization.LogRegularModels.spec A) := by
  obtain ⟨hWv, -, hMod, -, htube, hZ⟩ := hm.var hM
  have hOver : LiesOver W F.X := hMod.1
  obtain ⟨S, hS, hSA, hSne, hSe⟩ := exists_finite_span_eq_pull hv hi F.var hWv hOver F.idl hA hAW
  let Φ : normalizedSeminorms A S → Desingularization.LogRegularModels.SeminormPoint k K := fun v => toPoint v.2.1
  have hcont : @Continuous (normalizedSeminorms A S) (Desingularization.LogRegularModels.SeminormPoint k K) _ F.normTopology Φ := by
    refine continuous_iInf_rng.2 fun J => continuous_induced_rng.2 ?_
    obtain ⟨T, hT, hTA, hTne, hTe⟩ := exists_finite_span_eq_pull hv hi F.var hWv hOver J.2.1 hA hAW
    have hne : hT.toFinset.Nonempty := by simpa using hTne
    have key : ∀ v : normalizedSeminorms A S, Desingularization.LogRegularModels.idealNorm F.X J.1 (Φ v) = hT.toFinset.sup' hne (fun t => evalOrZero v.1 t) := by
      intro v
      obtain ⟨R', hR', cR'⟩ := exists_mem_spec_toPoint_hasCenter hp v.2.1
      obtain ⟨⟨g, hg, e⟩, hle⟩ := exists_mem_idealNorm_eq_of_pull_span_eq hp F.var hWv hOver J.2.1 hAW hT hTA hTne hTe hR' cR'
      apply le_antisymm
      · rw [e, toPoint_v_eq_evalOrZero v.2.1 (hTA hg)]
        exact Finset.le_sup' (fun t => evalOrZero v.1 t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => ?_
        have ht' := hT.mem_toFinset.1 ht
        rw [← toPoint_v_eq_evalOrZero v.2.1 (hTA ht')]
        exact hle t ht'
    have e : (Desingularization.LogRegularModels.idealNorm F.X J.1 ∘ Φ) = fun v : normalizedSeminorms A S => hT.toFinset.sup' hne (fun t => evalOrZero v.1 t) := funext key
    rw [e]
    exact Continuous.finset_sup'_apply (f := fun t (v : normalizedSeminorms A S) => evalOrZero v.1 t) hne
      fun t _ => (continuous_evalOrZero t).comp continuous_subtype_val
  have hrange : Set.range Φ = F.link ∩ F.tube (Desingularization.LogRegularModels.spec A) := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hg, hle, s, hs, hse⟩ := v.2
      have hRA : (Φ v).R ∈ Desingularization.LogRegularModels.spec A := toPoint_mem_spec _
      obtain ⟨R', hR', cR'⟩ := exists_mem_spec_toPoint_hasCenter hp v.2.1
      have hb : v.1 ⟨s, hSA hs⟩ ≠ 0 := by
        rw [← evalOrZero_of_mem v.1 (hSA hs), hse]; exact (Real.exp_pos _).ne'
      have h1 : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π (Φ v).R := by
        rw [hSe _ hRA]
        exact one_mem_spanIn_of_isUnit hs (isUnitIn_localizationAt (p := ker v.2.1) (b := ⟨s, hSA hs⟩) hb)
      have hX := (hZ _).1 ⟨hAW hRA, h1⟩
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := exists_mem_idealNorm_eq_of_pull_span_eq hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      refine ⟨⟨?_, ?_⟩, hX.1, hX.2, R', hR', cR'⟩
      · rw [← htube]; exact ⟨hX.1, hX.2, R', hAW hR', cR'⟩
      · apply le_antisymm
        · rw [e, toPoint_v_eq_evalOrZero v.2.1 (hSA hg')]; exact hle g hg'
        · have := hle' s hs
          rwa [toPoint_v_eq_evalOrZero v.2.1 (hSA hs), hse] at this
    · rintro ⟨hL, hRX, h1, R', hR', cR'⟩
      have hAR : A ≤ u.R := (le_of_mem_spec hR').trans cR'.1
      have hg : TubePointsSeparatedByIdealNorms.IsBoundedMulNonarchimedean (fun a : A => u.v a) :=
        { one := by simpa using u.one
          zero := by simpa using toFun_zero cR'
          mul := fun a b => by simpa using u.mul a (hAR a.2) b (hAR b.2)
          add := fun a b => by simpa using u.add a (hAR a.2) b (hAR b.2)
          nonneg := fun a => u.nonneg _
          le_one := fun a => (cR'.2 a ((le_of_mem_spec hR') a.2)).1 }
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := exists_mem_idealNorm_eq_of_pull_span_eq hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      have hn : Desingularization.LogRegularModels.idealNorm F.X F.π u = Real.exp (-1) := hL.2
      have hvM : (fun a : A => u.v a) ∈ normalizedSeminorms A S :=
        ⟨hg, fun s hs => by rw [evalOrZero_of_mem _ (hSA hs), ← hn]; exact hle' s hs,
          g, hg', by rw [evalOrZero_of_mem _ (hSA hg'), ← hn, e]⟩
      refine ⟨⟨_, hvM⟩, ?_⟩
      apply hp.ext (A := A) (toPoint_mem_spec _) (hv.chart_mem hWv hAW ((hZ _).2 ⟨hRX, h1⟩).1 hAR)
      intro f hf
      exact toPoint_v hg ⟨f, hf⟩
  exact ⟨S, isCompact_normalizedSeminorms hS, hcont, hrange⟩

end Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology
