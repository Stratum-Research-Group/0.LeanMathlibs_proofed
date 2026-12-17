import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FullDimensional
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LocallyFiniteLevelIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.GeneralizingStrata
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.StratumDescent
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.FormMonomials
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CoherentLevelIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CellCharts
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem isPoint_of_mem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K}
    (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.exists_isAffineChart_mem_spec hW hR
  exact ⟨A, hA, hRA⟩

theorem levelIdealLocallyFinitelyGenerated_of_stratumDescends (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g)
    (hSD : StratumDescendsOfVertical.{u}) (hSN : ExistsChartOfGeneralizingStrata.{u}) : LevelIdealLocallyFinitelyGenerated.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s R hRV hRv
  classical
  have hLL := hL p kk g
  have hsp := hVerticalPointsBijective kk g (K i) (V i) (L i) s (hV i)
  have hB := hLL.specLocalization_properties (L i).toDiscreteSubfieldOver
  have hP := hsp.1 R hRV hRv
  obtain ⟨C, he₂, hy₂, hW₂, ht₂⟩ := (hS.2.1 i).2 R hRV hRv
  obtain ⟨τ₂, hτ₂⟩ := exists_valuation_vertex_eq_uniformizer_zpow (L₂ i).toDiscreteSubfieldOver C.t ht₂
  have he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (he₂ a)
  have hy : ∀ a, C.y a ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (hy₂ a)
  have hW : ∀ a, C.W a ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (hW₂ a)
  choose ys hys using hy
  choose Ws hWs using hW
  have hϖ : (L i).ϖ ^ c = (L₂ i).ϖ := by
    have := hRam.2.2.1; rw [← hRam.2.1 i, ← hL2 i] at this; exact this
  have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
    rw [hτ₂ s a]
    show g.vE (L₂ i).ϖ ^ τ₂ s a = _
    rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
  have ht : ∀ s a, ((C.t s a : g.Eb)) ∈ (L i).E := fun s a => (hRam.1 i).1 (ht₂ s a)
  obtain ⟨C', hC's⟩ := hCD p kk g (K i) (L i) R (hF i) hRv hP C he (fun a => ⟨ys a, hys a⟩) (fun a => ⟨Ws a, hWs a⟩) ht
  obtain ⟨E, hcc⟩ := hCC p kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  obtain ⟨F, hFsub, hFgen⟩ := exists_finset_sub_mem_dualConeMonoid_of_mem_idealExponents E (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
  obtain ⟨N, hN⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_nsmul_single_last_mem_idealExponents E hcc.1 (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
  obtain ⟨f₀, hf₀F, hf₀⟩ := hFgen _ hN
  have hQ : ∀ a, a ∈ dualConeMonoid E c (Vc (cellAt i R)) ↔ a ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) :=
    fun a => (hcc.2.2 (powExponent c a)).symm.trans (mem_levelMonoid_natCast_mul_iff τ₂ c a).symm
  have hGLi : ∀ R' ∈ V i, IsVertical g R' → HasLogCoordOfLevel (L i) R' := fun R' hR' hv => by
    obtain ⟨C₁, h1, h2, h3, h4⟩ := (hS.2.1 i).2 R' hR' hv
    exact ⟨C₁, fun a => mem_range_inclusion_mono (hRam.1 i) (h1 a), fun a => mem_range_inclusion_mono (hRam.1 i) (h2 a),
      fun a => mem_range_inclusion_mono (hRam.1 i) (h3 a),
      fun s a => (show ((L₂ i).E, (L₂ i).incl.fieldRange) ≤ ((L i).E, (L i).incl.fieldRange) from hRam.1 i).1 (h4 s a)⟩
  obtain ⟨A₀, hA₀, hRA₀, hA₀X, hstr⟩ := hSN p kk g (K i) (L i) (V i) s R (hF i) (hV i) (hG i)
    (fun R' hR' hv => ⟨hGLi R' hR' hv, (hS.2.2.1 i R' hR' hv).2.1⟩) hRV hRv
  obtain ⟨s₀, hs₀A, hs₀U, a₀, hLC'⟩ := exists_isLogChart_away_uniformizerIdeal (L i) C he ht ys hys Ws hWs C' hC's
    (ValuedFieldAxioms.logChartNearGoodPoint (L i).valuation (hLL.valuedFieldFoundations (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) A₀ hA₀ hRA₀
  have ht' := valuation_levelVertices (L i) C.t ht hτ
  obtain ⟨hA, hspec⟩ := hB.away_chart hA₀ hs₀A hs₀U.2.1
  refine ⟨_, {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f}, hA, by rw [hspec]; exact ⟨hRA₀, hs₀U⟩,
    (F.finite_toSet.image fun f => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f).subset (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩), ⟨?_, fun S' hS' => ?_⟩, _, ⟨f₀, hf₀F, rfl⟩, Units.ne_zero _⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC' (mem_levelMonoid_of_mem_idealExponents hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf))
  · have hS'A₀ : S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := by rw [hspec] at hS'; exact hS'.1
    by_cases hv : (L i).uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S'
    · obtain ⟨R₁, hR₁V, hR₁v, rfl⟩ := hsp.2 S' (hA₀X hS'A₀) hv
      rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.levelIdealOfVertical_restrictSubalgebra_of_isVertical (L i) _ hsp.1 hR₁V hR₁v]
      have hP₁ := hsp.1 R₁ hR₁V hR₁v
      have hGL : HasLogCoordOfLevel (L i) R₁ := hGLi R₁ hR₁V hR₁v
      obtain ⟨η, -, -, hunη, -, hdn, -⟩ := hSD p kk g (K i) (L i) R₁ (hF i) hR₁v hP₁ hGL fun L' hL' =>
        isPoint_of_mem (hSp kk g (K i) L' (V i) (hV i)
          (isCoveredByFormCharts_mono hL' (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1))).some.var
          ((hSp kk g (K i) L' (V i) (hV i) (isCoveredByFormCharts_mono hL' (isCoveredByFormCharts_mono (hRam.1 i) (hS.2.1 i).1))).some.sub R₁ hR₁V)
      exact restrictSet_concaveFunctionIdeal_eq_span_laurentMonomial p hLL hS hO hk i hϖ hRV hRv hR₁V hR₁v hFF hP₁ (hstr R₁ hR₁V hR₁v hS'A₀) C he₂ he τ₂ hτ₂ E hcc ht' hLC' hS'
        (fun m hm hu => (hunη m hm).1 (hdn ▸ hu)) F hFsub hFgen
    · have hne : ¬ ∃ R' ∈ V i, IsVertical g R' ∧ S' = (L i).restrictSubalgebra R' := by
        rintro ⟨R', -, hRv', rfl⟩; exact hv (uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical (L i) hRv')
      rw [levelIdealOfVertical_eq_of_not_exists_vertical (L i) _ hne]
      have hpS : (L i).uniformizerForm ∈ S' := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerForm_mem (L i) S'
      have hUS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S' (L i).uniformizerForm := by by_contra hn; exact hv ⟨hpS, hn⟩
      have hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ S' :=
        fun b hb => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.le_of_mem_spec hS' (termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC' hb)
      have hd := (hQ _).1 hf₀
      have hf₀Q := mem_levelMonoid_of_mem_idealExponents hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf₀F)
      have hprod : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f₀ *
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (N • (Pi.single (Fin.last C.r) (1 : ℤ)) - f₀) = (L i).uniformizerForm ^ N := by
        rw [← _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.laurentMonomial_add, add_sub_cancel]; exact prod_coordsOfMemRange_zpow_single_last (L i) C.e he N
      have hU0 := isUnitIn_left_of_mul (hmem _ hf₀Q) (hmem _ hd) (hprod ▸ _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isUnitIn_pow hUS N)
      have hXS : {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} ⊆ (S' : Set (L i).FormField) := by
        rintro _ ⟨f, hf, rfl⟩
        exact hmem f (mem_levelMonoid_of_mem_idealExponents hcc (hO.2.1 (cellAt i R)) (hk _) (hFsub hf))
      exact (span_eq_of_isUnitIn_mem S' hXS ⟨f₀, hf₀F, rfl⟩ hU0).symm

theorem existsCoherentLevelIdeal_of_stratumDescends (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u}) (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g)
    (hSD : StratumDescendsOfVertical.{u}) (hSN : ExistsChartOfGeneralizingStrata.{u}) : ExistsCoherentLevelIdeal.{u} :=
  existsCoherentLevelIdeal_of_locallyFinitelyGenerated hCC hCD hFF hVerticalPointsBijective hL (levelIdealLocallyFinitelyGenerated_of_stratumDescends hSp hVerticalPointsBijective hCC hCD hFF hL hSD hSN)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
