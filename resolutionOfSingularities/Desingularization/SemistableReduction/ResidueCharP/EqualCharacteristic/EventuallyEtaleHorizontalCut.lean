import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCutLogChart
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ClosureIdealRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupFunctionField
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

theorem exists_isLogChart_restrict_of_isEtaleCutChart {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (hξ : ξ ∈ A.variety)
    (A₃ : Subalgebra g.vE.integer A.K) (h : IsEtaleCutChart A ξ c A₃) :
    ∃ (sE : Finset g.Eb) (sK : Finset A.K), ∀ L : FunctionFieldForm g A.K, LevelContains L sE sK →
      ∃ (c' d : ℕ) (yw : Fin c' → L.FormField) (Ww : Fin d → L.FormField) (b : Fin c ↪ Fin c'),
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal (L.restrictSubalgebra A₃) (r := 0) (fun i => i.elim0) Set.univ yw Ww (1, 0) ∧
        L.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A₃) ∧
        ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃, L.restrictSubalgebra R ≤ L.restrictSubalgebra ξ →
          Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (Set.range fun l => yw (b l)) := by
  obtain ⟨c', d, y, W, b, a₀, hLC, -, hcl, hyN⟩ := h
  obtain ⟨sE, sK, hf⟩ := exists_isLogChartWith_on_form_of_isLogChart A.F.π A₃ 0 c' d Fin.elim0 _ y W a₀ hLC
  refine ⟨sE, sK, fun L hL => ?_⟩
  obtain ⟨e', yw, Ww, m, t, -, hY, hWe, hQ, hA, hlg, hsp⟩ := hf L hL
  subst hY hWe
  have hE0 : inclUnits L (fun i : Fin 0 => i.elim0 : Fin 0 → L.FormFieldˣ) = Fin.elim0 := funext fun i => i.elim0
  have hI := hLC.2.2.2.1
  rw [← hE0] at hI
  obtain ⟨hPA, -⟩ := hLC.2.2.1
  have hyA : ∀ l, yw (b l) ∈ L.restrictSubalgebra A₃ := fun l => hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨b l, rfl⟩)))
  refine ⟨c', d, yw, Ww, b, isLogChart_uniformizerIdeal_of_isLogChartWith L _ t e' yw Ww hQ hlg (logMonomialsLinearIndependent_of_inclusion L _ yw Ww _ _ hI), hsp, fun R hR hle => ?_⟩
  exact closureIdeal_restrictSubalgebra_eq_span L A₃ hA ξ (essPoint_and_isLocal_of_mem_variety A.F.var hξ).2 yw b hcl hyN hyA R (hsp ▸ ⟨R, hR, rfl⟩) hle

theorem eventuallyEtaleHorizontalCutAtLevel_of_logChartNearGoodPoint {kk : Type u} [Field kk] (g : RankOneBase kk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) (hCl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsCoherentClosureOfHorizontal g.vE) : EventuallyEtaleHorizontalCutAtLevel g := by
  classical
  intro A ξ c _ hξ hne h1 _ hcut
  have hV := NormalizedBlowupCharts.varietyProperties_rankOneBase g
  have hn : Nonempty (FunctionFieldForm g A.K) := nonempty_functionFieldForm fieldFormExists (isFunctionField_of_equivariantVariety A.F)
  set H : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE A.K := {R ∈ A.variety | Algebra.adjoin g.vE.integer {(algebraMap g.Eb A.K A.F.ϖ)⁻¹} ≤ R} with hHdef
  have hHo : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace H A.variety :=
    (hV.above A.F.var (Subalgebra.fg_adjoin_finset {(algebraMap g.Eb A.K A.F.ϖ)⁻¹} |> fun h => by simpa using h)).1
  have hH : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety H := hV.openVar A.K H A.variety A.F.var hHo
    ⟨ξ, hξ, Algebra.adjoin_le (Set.singleton_subset_iff.2 ((one_mem_boundaryIdeal_iff_inv_mem A.F hξ).1 h1))⟩
  let U : ({t : A.K // t ∉ ξ} ⊕ {A₃ : Subalgebra g.vE.integer A.K // IsEtaleCutChart A ξ c A₃}) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE A.K :=
    Sum.elim (fun t => {R ∈ H | Algebra.adjoin g.vE.integer {t.1} ≤ R}) (fun A₃ => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃.1)
  have hUo : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace (U i) H := by
    rintro (t | ⟨A₃, hA₃⟩)
    · exact (hV.above hH (Subalgebra.fg_adjoin_finset {t.1} |> fun h => by simpa using h)).1
    · obtain ⟨hX, hch, hc⟩ := spec_subset_variety_and_isAffineChart_of_isEtaleCutChart hA₃
      refine ⟨fun R hR => ⟨hX hR, Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)⟩, fun R hR => ⟨A₃, hch, hR, subset_rfl⟩⟩
      rw [← map_inv₀]
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR (hc _)
  obtain ⟨s, hs, hsU⟩ := hV.subcover U hH hUo
  have hcov : ∀ R ∈ H, ∃ i ∈ s, R ∈ U i := by
    intro R hRH
    have hmem : R ∈ ⋃ i, U i := by
      by_cases hle : R ≤ ξ
      · obtain ⟨A₃, hA₃, hRA₃⟩ := exists_isEtaleCutChart_mem_spec hGC hCl A ξ c hξ hne h1 hcut R hRH.1 hle
          ((one_mem_boundaryIdeal_iff_inv_mem A.F hRH.1).2 (hRH.2 (Algebra.subset_adjoin rfl)))
        exact Set.mem_iUnion.2 ⟨Sum.inr ⟨A₃, hA₃⟩, hRA₃⟩
      · obtain ⟨t, htR, htξ⟩ := SetLike.not_le_iff_exists.1 hle
        exact Set.mem_iUnion.2 ⟨Sum.inl ⟨t, htξ⟩, hRH, Algebra.adjoin_le (Set.singleton_subset_iff.2 htR)⟩
    rw [hsU] at hmem
    obtain ⟨i, hi, hRi⟩ := Set.mem_iUnion₂.1 hmem
    exact ⟨i, hi, hRi⟩
  have hch : ∀ A₃ : {A₃ : Subalgebra g.vE.integer A.K // IsEtaleCutChart A ξ c A₃}, ∃ (sE : Finset g.Eb) (sK : Finset A.K),
      ∀ L : FunctionFieldForm g A.K, LevelContains L sE sK → ∃ (c' d : ℕ) (yw : Fin c' → L.FormField) (Ww : Fin d → L.FormField) (b : Fin c ↪ Fin c'),
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal (L.restrictSubalgebra A₃.1) (r := 0) (fun i => i.elim0) Set.univ yw Ww (1, 0) ∧
        L.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃.1 = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A₃.1) ∧
        ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃.1, L.restrictSubalgebra R ≤ L.restrictSubalgebra ξ →
          Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (Set.range fun l => yw (b l)) :=
    fun A₃ => exists_isLogChart_restrict_of_isEtaleCutChart A ξ c hξ A₃.1 A₃.2
  choose fE fK hf using hch
  let sE : Finset g.Eb := hs.toFinset.biUnion fun i => Sum.elim (fun _ => ∅) fE i
  let sK : Finset A.K := hs.toFinset.biUnion fun i => Sum.elim (fun t => {t.1}) fK i
  obtain ⟨L₀, hL₀⟩ := eventuallyLarge_levelContains fieldFormsDirected g A.K hn sE sK
  refine ⟨L₀, fun L hLL R hRX hle hU => ?_⟩
  obtain ⟨R', hR'X, rfl⟩ := hRX
  have hL := hL₀ L hLL
  have hUo' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' (L.incl L.uniformizerForm) := (isUnitIn_restrictSubalgebra_iff L R' _).1 hU
  have hp : L.incl L.uniformizerForm = algebraMap g.Eb A.K L.ϖ := L.compat L.subfieldUniformizer
  rw [hp] at hUo'
  have hinv : (algebraMap g.Eb A.K A.F.ϖ)⁻¹ ∈ R' := inv_mem_of_isUnitIn_of_valuation_lt_one L.ne L.lt hUo' (boundaryConstant_ne_zero_and_valuation_lt_one A.F).1
  obtain ⟨i, hi, hRi⟩ := hcov R' ⟨hR'X, Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv)⟩
  have his : i ∈ hs.toFinset := hs.mem_toFinset.2 hi
  rcases i with ⟨t, htξ⟩ | ⟨A₃, hA₃⟩
  · exfalso
    have htR : t ∈ R' := hRi.2 (Algebra.subset_adjoin rfl)
    obtain ⟨w, hw⟩ := hL.2 t (Finset.mem_biUnion.2 ⟨_, his, by simp⟩)
    have hwR : w ∈ L.restrictSubalgebra R' := show L.incl w ∈ R' by rw [hw]; exact htR
    have hwξ : L.incl w ∈ ξ := hle hwR
    rw [hw] at hwξ
    exact htξ hwξ
  · have h1 : fE ⟨A₃, hA₃⟩ ⊆ sE := fun x hx => Finset.mem_biUnion.2 ⟨Sum.inr ⟨A₃, hA₃⟩, his, hx⟩
    have h2 : fK ⟨A₃, hA₃⟩ ⊆ sK := fun x hx => Finset.mem_biUnion.2 ⟨Sum.inr ⟨A₃, hA₃⟩, his, hx⟩
    have hLA := hf ⟨A₃, hA₃⟩ L (hL.mono h1 h2)
    obtain ⟨c', d, yw, Ww, b, hLog, hsp, hcl⟩ := hLA
    obtain ⟨hX, -, -⟩ := spec_subset_variety_and_isAffineChart_of_isEtaleCutChart hA₃
    refine ⟨L.restrictSubalgebra A₃, c', d, yw, Ww, b, hLog, hsp ▸ ⟨R', hRi, rfl⟩, ?_, hcl R' hRi hle⟩
    rw [← hsp]
    rintro _ ⟨R'', hR'', rfl⟩
    exact ⟨R'', hX hR'', rfl⟩

end Desingularization.SemistableReduction.LevelIdeals
