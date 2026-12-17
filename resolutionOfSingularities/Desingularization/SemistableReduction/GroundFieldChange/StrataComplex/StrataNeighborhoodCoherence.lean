import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealCoherenceOnCharts
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.VerticalCriterion
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.MinimalStratumNeighborhood
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StratumDescentOfGoodLevel

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem modelIdealVertical_of_strataNeighborhood (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hSP : FormModelVerticalPointsBijective.{u}) (hCC : ExistsCellChartOverAllGrounds.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g)
    (hSD : StratumDescendsOfGoodLevel.{u}) (hSN : ExistsChartNeighborhoodWithMinimalStratum.{u}) : VerticalCriterionOverAllGrounds.{u} := by
  intro kk _ _ _ g _ h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s R hRV hRv
  classical
  have hLL := hL kk g
  have hsp := hSP kk g (K i) (V i) (L i) s (hV i)
  have hB := hLL.specLocalizationProperties (L i).toDiscreteSubfieldOver
  have hP := hsp.1 R hRV hRv
  obtain ⟨C, he₂, hy₂, hW₂, ht₂⟩ := (hS.2.1 i).2 R hRV hRv
  obtain ⟨τ₂, hτ₂⟩ := exists_valuation_vertex_eq_uniformizer_zpow (L₂ i).toDiscreteSubfieldOver C.t ht₂
  have he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (he₂ a)
  have hy : ∀ a, C.y a ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (hy₂ a)
  have hW : ∀ a, C.W a ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (hW₂ a)
  choose ys hys using hy
  choose Ws hWs using hW
  have hϖ : (L i).ϖ ^ c = (L₂ i).ϖ := by
    have := hRam.2.2.1
    rw [← hRam.2.1 i, ← hL2 i] at this
    exact this
  have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
    rw [hτ₂ s a]
    show g.vE (L₂ i).ϖ ^ τ₂ s a = _
    rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
  have ht : ∀ s a, ((C.t s a : g.Eb)) ∈ (L i).E := fun s a => (hRam.1 i).1 (ht₂ s a)
  obtain ⟨C', hC's⟩ := hCD kk g (K i) (L i) R (hF i) hRv hP C he (fun a => ⟨ys a, hys a⟩) (fun a => ⟨Ws a, hWs a⟩) ht
  obtain ⟨E, hcc⟩ := hCC kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  obtain ⟨F, hFsub, hFgen⟩ := exists_finset_sub_mem_dualConeMonoid_of_mem_idealExponents E (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
  obtain ⟨N, hN⟩ := exists_nsmul_single_last_mem_idealExponents E hcc.1 (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
  obtain ⟨f₀, hf₀F, hf₀⟩ := hFgen _ hN
  have hQ : ∀ a, a ∈ dualConeMonoid E c (Vc (cellAt i R)) ↔ a ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) :=
    fun a => (hcc.2.2 (powExponent c a)).symm.trans (mem_levelMonoid_natCast_mul_iff τ₂ c a).symm
  have hGLi : ∀ R' ∈ V i, IsVertical g R' → HasLogCoordOfLevel (L i) R' := fun R' hR' hv => by
    obtain ⟨C₁, h1, h2, h3, h4⟩ := (hS.2.1 i).2 R' hR' hv
    exact ⟨C₁, fun a => mem_range_inclusion_mono (hRam.1 i) (h1 a), fun a => mem_range_inclusion_mono (hRam.1 i) (h2 a),
      fun a => mem_range_inclusion_mono (hRam.1 i) (h3 a),
      fun s a => (show ((L₂ i).E, (L₂ i).incl.fieldRange) ≤ ((L i).E, (L i).incl.fieldRange) from hRam.1 i).1 (h4 s a)⟩
  obtain ⟨A₀, hA₀, hRA₀, hA₀X, hstr⟩ := hSN kk g (K i) (L i) (V i) s R (hF i) (hV i) (hG i)
    (fun R' hR' hv => ⟨hGLi R' hR' hv, (hS.2.2.1 i R' hR' hv).2.1⟩) hRV hRv
  obtain ⟨s₀, hs₀A, hs₀U, a₀, hLC'⟩ := exists_isLogChart_away_uniformizerIdeal (L i) C he ht ys hys Ws hWs C' hC's
    (LogChartAxioms.logChartNearGoodPoint (L i).valuation (hLL.openE (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) A₀ hA₀ hRA₀
  have ht' := valuation_levelVertices (L i) C.t ht hτ
  obtain ⟨hA, hspec⟩ := hB.away_chart hA₀ hs₀A hs₀U.2.1
  refine ⟨_, {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f}, hA, by rw [hspec]; exact ⟨hRA₀, hs₀U⟩,
    (F.finite_toSet.image fun f => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f).subset (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩), ⟨?_, fun S' hS' => ?_⟩, _, ⟨f₀, hf₀F, rfl⟩, Units.ne_zero _⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC' (idealExponents_subset_levelMonoid hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf))
  · have hS'A₀ : S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := by
      rw [hspec] at hS'
      exact hS'.1
    by_cases hv : (L i).uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S'
    · obtain ⟨R₁, hR₁V, hR₁v, rfl⟩ := hsp.2 S' (hA₀X hS'A₀) hv
      rw [levelIdealOfVertical_restrictSubalgebra_of_isVertical (L i) _ hsp.1 hR₁V hR₁v]
      have hP₁ := hsp.1 R₁ hR₁V hR₁v
      have hGL : HasLogCoordOfLevel (L i) R₁ := hGLi R₁ hR₁V hR₁v
      obtain ⟨η, -, -, hunη, -, hdn, -⟩ := hSD kk g (K i) (L i) R₁ (hF i) hR₁v hP₁ hGL fun L' hL' =>
        isPoint_of_isPointDefinedOverForm (hSp kk g (K i) L' (V i) (hV i)
          (isCoveredByFormCharts_mono hL' (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1))).some.var
          ((hSp kk g (K i) L' (V i) (hV i) (isCoveredByFormCharts_mono hL' (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1))).some.sub R₁ hR₁V)
      exact triangulationIdeal_eq_span_monomials hLL hS hO hk i hϖ hRV hRv hR₁V hR₁v hFF hP₁ (hstr R₁ hR₁V hR₁v hS'A₀) C he₂ he τ₂ hτ₂ E hcc ht' hLC' hS'
        (fun m hm hu => (hunη m hm).1 (hdn ▸ hu)) F hFsub hFgen
    · have hne : ¬ ∃ R' ∈ V i, IsVertical g R' ∧ S' = (L i).restrictSubalgebra R' := by
        rintro ⟨R', -, hRv', rfl⟩
        exact hv (uniformizerForm_mem_nonunitsIn_of_isVertical (L i) hRv')
      rw [levelIdealOfVertical_apply_of_not_isVertical (L i) _ hne]
      have hpS : (L i).uniformizerForm ∈ S' := uniformizerForm_mem (L i) S'
      have hUS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S' (L i).uniformizerForm := by
        by_contra hn
        exact hv ⟨hpS, hn⟩
      have hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ S' :=
        fun b hb => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.le_of_mem_spec hS' (termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC' hb)
      have hd := (hQ _).1 hf₀
      have hf₀Q := idealExponents_subset_levelMonoid hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf₀F)
      have hprod : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f₀ *
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (N • (Pi.single (Fin.last C.r) (1 : ℤ)) - f₀) = (L i).uniformizerForm ^ N := by
        rw [← laurentMonomial_add_eq_mul, add_sub_cancel]
        exact prod_coordsOfMemRange_zpow_single_last (L i) C.e he N
      have hU0 := isUnitIn_left_of_isUnitIn_mul (hmem _ hf₀Q) (hmem _ hd) (hprod ▸ isUnitIn_pow_of_isUnitIn hUS N)
      have hXS : {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} ⊆ (S' : Set (L i).FormField) := by
        rintro _ ⟨f, hf, rfl⟩
        exact hmem f (idealExponents_subset_levelMonoid hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf))
      exact (span_eq_top_of_isUnitIn S' hXS ⟨f₀, hf₀F, rfl⟩ hU0).symm

theorem modelIdealCoherent_of_strataNeighborhood (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hSP : FormModelVerticalPointsBijective.{u}) (hCC : ExistsCellChartOverAllGrounds.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g)
    (hSD : StratumDescendsOfGoodLevel.{u}) (hSN : ExistsChartNeighborhoodWithMinimalStratum.{u}) : CoherenceCriterionOverAllGrounds.{u} :=
  modelIdealCoherent_of_modelIdealVertical hCC hCD hFF hSP hL (modelIdealVertical_of_strataNeighborhood hSp hSP hCC hCD hFF hL hSD hSN)

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
