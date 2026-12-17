import Foliation.Curves.GlobalStep.CompactnessOverCharts

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_compact_seminorms_range_eq_tube_of_chart (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : ModelProperties k) {j} {F : GradedVarietyWithBoundary k K j} {W : Model k K}
    {A : Subalgebra k K} (hM : F.IsModel W) (hA : IsAffineChart A) (hAW : spec A ⊆ W) :
    ∃ S : Set K, IsCompact (normalizedMulSeminorms A S) ∧
      @Continuous (normalizedMulSeminorms A S) (SeminormPoint k K) _ F.normTopology (fun v => ptOfMulSeminorm v.2.1) ∧
      Set.range (fun v : normalizedMulSeminorms A S => ptOfMulSeminorm v.2.1) = F.normalizedTubePoints ∩ F.tube (spec A) := by
  obtain ⟨hWv, -, hMod, -, htube, hZ⟩ := hm.isVariety_and_modif_of_isModel hM
  have hOver : LiesOver W F.space := hMod.1
  obtain ⟨S, hS, hSA, hSne, hSe⟩ := exists_finite_generators_pull_on_chart hv hi F.isVariety hWv hOver F.isCoherentIdeal_boundaryIdeal hA hAW
  let Φ : normalizedMulSeminorms A S → SeminormPoint k K := fun v => ptOfMulSeminorm v.2.1
  have hcont : @Continuous (normalizedMulSeminorms A S) (SeminormPoint k K) _ F.normTopology Φ := by
    refine continuous_iInf_rng.2 fun J => continuous_induced_rng.2 ?_
    obtain ⟨T, hT, hTA, hTne, hTe⟩ := exists_finite_generators_pull_on_chart hv hi F.isVariety hWv hOver J.2.1 hA hAW
    have hne : hT.toFinset.Nonempty := by simpa using hTne
    have key : ∀ v : normalizedMulSeminorms A S, idealNorm F.space J.1 (Φ v) = hT.toFinset.sup' hne (fun t => evalOrZero v.1 t) := by
      intro v
      obtain ⟨R', hR', cR'⟩ := exists_centre_ptOfMulSeminorm hp v.2.1
      obtain ⟨⟨g, hg, e⟩, hle⟩ := inorm_pull_eq_max_generators hp F.isVariety hWv hOver J.2.1 hAW hT hTA hTne hTe hR' cR'
      apply le_antisymm
      · rw [e, ptOfMulSeminorm_v_eq_evalOrZero v.2.1 (hTA hg)]
        exact Finset.le_sup' (fun t => evalOrZero v.1 t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => ?_
        have ht' := hT.mem_toFinset.1 ht
        rw [← ptOfMulSeminorm_v_eq_evalOrZero v.2.1 (hTA ht')]
        exact hle t ht'
    have e : (idealNorm F.space J.1 ∘ Φ) = fun v : normalizedMulSeminorms A S => hT.toFinset.sup' hne (fun t => evalOrZero v.1 t) := funext key
    rw [e]
    exact Continuous.finset_sup'_apply (f := fun t (v : normalizedMulSeminorms A S) => evalOrZero v.1 t) hne
      fun t _ => (continuous_evalOrZero t).comp continuous_subtype_val
  have hrange : Set.range Φ = F.normalizedTubePoints ∩ F.tube (spec A) := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hg, hle, s, hs, hse⟩ := v.2
      have hRA : (Φ v).R ∈ spec A := ptOfMulSeminorm_ring_mem_spec _
      obtain ⟨R', hR', cR'⟩ := exists_centre_ptOfMulSeminorm hp v.2.1
      have hb : v.1 ⟨s, hSA hs⟩ ≠ 0 := by
        rw [← evalOrZero_of_mem v.1 (hSA hs), hse]; exact (Real.exp_pos _).ne'
      have h1 : (1 : K) ∈ pullback F.space F.π (Φ v).R := by
        rw [hSe _ hRA]
        exact one_mem_spanIn_of_isUnitIn hs (isUnitIn_localizationAt (p := mulSeminormKer v.2.1) (b := ⟨s, hSA hs⟩) hb)
      have hX := (hZ _).1 ⟨hAW hRA, h1⟩
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := inorm_pull_eq_max_generators hp F.isVariety hWv hOver F.isCoherentIdeal_boundaryIdeal hAW hS hSA hSne hSe hR' cR'
      refine ⟨⟨?_, ?_⟩, hX.1, hX.2, R', hR', cR'⟩
      · rw [← htube]; exact ⟨hX.1, hX.2, R', hAW hR', cR'⟩
      · apply le_antisymm
        · rw [e, ptOfMulSeminorm_v_eq_evalOrZero v.2.1 (hSA hg')]; exact hle g hg'
        · have := hle' s hs
          rwa [ptOfMulSeminorm_v_eq_evalOrZero v.2.1 (hSA hs), hse] at this
    · rintro ⟨hL, hRX, h1, R', hR', cR'⟩
      have hAR : A ≤ u.R := (le_of_mem_spec hR').trans cR'.1
      have hg : IsUltrametricMulSeminormLeOne (fun a : A => u.v a) :=
        { map_one := by simpa using u.one
          map_zero := by simpa using toFun_zero cR'
          map_mul := fun a b => by simpa using u.mul a (hAR a.2) b (hAR b.2)
          map_add_le_max := fun a b => by simpa using u.add a (hAR a.2) b (hAR b.2)
          nonneg := fun a => u.nonneg _
          le_one := fun a => (cR'.2 a ((le_of_mem_spec hR') a.2)).1 }
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := inorm_pull_eq_max_generators hp F.isVariety hWv hOver F.isCoherentIdeal_boundaryIdeal hAW hS hSA hSne hSe hR' cR'
      have hn : idealNorm F.space F.π u = Real.exp (-1) := hL.2
      have hvM : (fun a : A => u.v a) ∈ normalizedMulSeminorms A S :=
        ⟨hg, fun s hs => by rw [evalOrZero_of_mem _ (hSA hs), ← hn]; exact hle' s hs,
          g, hg', by rw [evalOrZero_of_mem _ (hSA hg'), ← hn, e]⟩
      refine ⟨⟨_, hvM⟩, ?_⟩
      apply hp.ext (A := A) (ptOfMulSeminorm_ring_mem_spec _) (hv.chart_mem hWv hAW ((hZ _).2 ⟨hRX, h1⟩).1 hAR)
      intro f hf
      exact ptOfMulSeminorm_v_coe hg ⟨f, hf⟩
  exact ⟨S, isCompact_normalizedMulSeminorms hS, hcont, hrange⟩

end Foliation.Curves.GlobalStep
