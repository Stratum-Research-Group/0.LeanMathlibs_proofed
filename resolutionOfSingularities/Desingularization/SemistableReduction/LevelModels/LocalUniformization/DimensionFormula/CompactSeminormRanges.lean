import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CompactChartTubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubePointsSeparated
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem exists_isCompact_normalizedSeminorms_range_eq (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hp : ValuationPointProperties vk) (hm : ModelProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {W : ModelSpace vk K}
    {A : Subalgebra vk.integer K} (hM : F.IsAdmissibleBlowup W) (hA : IsAffineChart A) (hAW : spec A ⊆ W) :
    ∃ S : Set K, IsCompact (normalizedSeminorms A S) ∧
      @Continuous (normalizedSeminorms A S) (SeminormPoint vk K) _ F.normTopology (fun v => toPoint v.2.1) ∧
      Set.range (fun v : normalizedSeminorms A S => toPoint v.2.1) = F.normalizedTube ∩ F.tube (spec A) := by
  obtain ⟨hWv, -, hMod, -, htube, hZ⟩ := hm.var hM
  have hOver : IsOver W F.X := hMod.1
  obtain ⟨S, hS, hSA, hSne, hSe⟩ := exists_finite_span_eq_pullback hv hi F.var hWv hOver F.idl hA hAW
  let Φ : normalizedSeminorms A S → SeminormPoint vk K := fun v => toPoint v.2.1
  have hcont : @Continuous (normalizedSeminorms A S) (SeminormPoint vk K) _ F.normTopology Φ := by
    refine continuous_iInf_rng.2 fun J => continuous_induced_rng.2 ?_
    obtain ⟨T, hT, hTA, hTne, hTe⟩ := exists_finite_span_eq_pullback hv hi F.var hWv hOver J.2.1 hA hAW
    have hne : hT.toFinset.Nonempty := by simpa using hTne
    have key : ∀ v : normalizedSeminorms A S, idealNorm F.X J.1 (Φ v) = hT.toFinset.sup' hne (fun t => evalOrZero v.1 t) := by
      intro v
      obtain ⟨R', hR', cR'⟩ := exists_hasCenter_toPoint hp v.2.1
      obtain ⟨⟨g, hg, e⟩, hle⟩ := exists_eq_idealNorm_and_le_of_pullback_eq_span hp F.var hWv hOver J.2.1 hAW hT hTA hTne hTe hR' cR'
      apply le_antisymm
      · rw [e, toPoint_toFun_eq_evalOrZero v.2.1 (hTA hg)]
        exact Finset.le_sup' (fun t => evalOrZero v.1 t) (hT.mem_toFinset.2 hg)
      · refine Finset.sup'_le _ _ fun t ht => ?_
        have ht' := hT.mem_toFinset.1 ht
        rw [← toPoint_toFun_eq_evalOrZero v.2.1 (hTA ht')]
        exact hle t ht'
    have e : (idealNorm F.X J.1 ∘ Φ) = fun v : normalizedSeminorms A S => hT.toFinset.sup' hne (fun t => evalOrZero v.1 t) :=
      funext key
    rw [e]
    exact Continuous.finset_sup'_apply (f := fun t (v : normalizedSeminorms A S) => evalOrZero v.1 t) hne
      fun t _ => (continuous_evalOrZero t).comp continuous_subtype_val
  have hrange : Set.range Φ = F.normalizedTube ∩ F.tube (spec A) := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hg, hle, s, hs, hse⟩ := v.2
      have hRA : (Φ v).R ∈ spec A := toPoint_support_mem_spec _
      obtain ⟨R', hR', cR'⟩ := exists_hasCenter_toPoint hp v.2.1
      have hb : v.1 ⟨s, hSA hs⟩ ≠ 0 := by
        rw [← evalOrZero_of_mem v.1 (hSA hs), hse]; exact (Real.exp_pos _).ne'
      have h1 : (1 : K) ∈ pullback F.X F.π (Φ v).R := by
        rw [hSe _ hRA]
        exact one_mem_span_of_isUnitIn hs (isUnitIn_localizationAt (p := ker v.2.1) (b := ⟨s, hSA hs⟩) hb)
      have hX := (hZ _).1 ⟨hAW hRA, h1⟩
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := exists_eq_idealNorm_and_le_of_pullback_eq_span hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      refine ⟨⟨?_, ?_⟩, hX.1, hX.2, R', hR', cR'⟩
      · rw [← htube]; exact ⟨hX.1, hX.2, R', hAW hR', cR'⟩
      · apply le_antisymm
        · rw [e, toPoint_toFun_eq_evalOrZero v.2.1 (hSA hg')]; exact hle g hg'
        · have := hle' s hs
          rwa [toPoint_toFun_eq_evalOrZero v.2.1 (hSA hs), hse] at this
    · rintro ⟨hL, hRX, h1, R', hR', cR'⟩
      have hAR : A ≤ u.R := (le_of_mem_spec hR').trans cR'.1
      have hg : TubePointsSeparated.IsIntegralSeminorm (fun a : A => u.v a) :=
        { one := by simpa using u.one
          zero := by simpa using toFun_zero cR'
          mul := fun a b => by simpa using u.mul a (hAR a.2) b (hAR b.2)
          add := fun a b => by simpa using u.add a (hAR a.2) b (hAR b.2)
          nonneg := fun a => u.nonneg _
          le_one := fun a => (cR'.2 a ((le_of_mem_spec hR') a.2)).1
          triv := u.triv.imp (fun h c => h c) (fun h c hc => h c (fun e => hc (Subtype.ext e))) }
      obtain ⟨⟨g, hg', e⟩, hle'⟩ := exists_eq_idealNorm_and_le_of_pullback_eq_span hp F.var hWv hOver F.idl hAW hS hSA hSne hSe hR' cR'
      have hn : idealNorm F.X F.π u = Real.exp (-1) := hL.2
      have hvM : (fun a : A => u.v a) ∈ normalizedSeminorms A S :=
        ⟨hg, fun s hs => by rw [evalOrZero_of_mem _ (hSA hs), ← hn]; exact hle' s hs,
          g, hg', by rw [evalOrZero_of_mem _ (hSA hg'), ← hn, e]⟩
      refine ⟨⟨_, hvM⟩, ?_⟩
      apply hp.ext (A := A) (toPoint_support_mem_spec _) (hv.chart_mem hWv hAW ((hZ _).2 ⟨hRX, h1⟩).1 hAR)
      intro f hf
      exact toPoint_toFun hg ⟨f, hf⟩
  exact ⟨S, isCompact_normalizedSeminorms hS, hcont, hrange⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.TubeTopology
