import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartExistence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerCoordinateExtension
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FullDimensional
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerForm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ResidueTranscendenceBasisDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.RationalCones.IdealExponentsDualCone
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CellCharts
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SubfieldUniformizerMonomials
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateMonotonicity
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescentOfSplitting
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateAscent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinatesOfLevel
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem eq_of_isConcaveFunctionIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {L₂ L : FunctionFieldForm g K}
    {n : ℕ} {r : Fin n → ℕ} {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {c k : ℕ} {cellAt : Subalgebra g.vE.integer K → Fin n} {ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)}
    {𝔨 𝔨' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (h : IsConcaveFunctionIdeal V L₂ L T ω c k cellAt ev 𝔨) (h' : IsConcaveFunctionIdeal V L₂ L T ω c k cellAt ev 𝔨') :
    ∀ R ∈ V, 𝔨 R = 𝔨' R := by
  intro R hR
  by_cases hv : IsVertical g R
  · rw [(h R hR).2 hv, (h' R hR).2 hv]
  · rw [(h R hR).1 hv, (h' R hR).1 hv]

theorem levelSemistable_of_concaveFunctionIdealCoherent (hIC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ConcaveFunctionIdealCoherent.{u}) (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hDn : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (hPts : FormModelVerticalPointsBijective.{u})
    (hLevelPropertiesOfDiscrete : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g) :
    _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelSemistable.{u} := by
  intro p _ kk _ _ _ g hR h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  classical
  have hl := hLevelPropertiesOfDiscrete p kk g
  have huniq := eq_of_isConcaveFunctionIdeal (hI i) (isConcaveFunctionIdeal_concaveFunctionIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i))
  refine ⟨?_, fun s 𝔍 h𝔍 hD S' hS' hv => ?_⟩
  · intro A hA hAL hAV
    obtain ⟨S, hSf, hSA, hgen⟩ := (hIC p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i).2
      A hA hAL hAV
    exact ⟨S, hSf, hSA, fun R hRA => by rw [huniq R (hAV hRA)]; exact hgen R hRA⟩
  · have hVr := hl.varietyProperties (L i).toDiscreteSubfieldOver
    have hN := hl.normalizedBlowupCharts (L i)
    have isPt : ∀ {W' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace (L i).valuation (L i).FormField}, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W' → ∀ {S₀}, S₀ ∈ W' → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S₀ := fun hW' S₀ hS₀ => by
      obtain ⟨A, hA, hSA, -⟩ := hVr.pt hW' hS₀
      exact ⟨A, hA, hSA⟩
    have hS'pt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S' := isPt (hN.var s.var h𝔍).1 hS'
    refine ⟨hS'pt, ?_⟩
    have hS'' := hS'
    obtain ⟨S, hS𝒳, j, -, -, A, -, -, hdom⟩ := hS''
    have hpS : (L i).uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S :=
      ⟨algebraMap_subfield_mem_subalgebra_formField (L i) S (L i).lt.le, fun hu => hv.2 ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩⟩
    obtain ⟨R, hRV, hRv, rfl⟩ := (hPts kk g (K i) (V i) (L i) s (hV i)).2 S hS𝒳 hpS
    have hP := (hPts kk g (K i) (V i) (L i) s (hV i)).1 R hRV hRv
    obtain ⟨C, he₂, hy₂, hW₂, ht₂⟩ := (hS.2.1 i).2 R hRV hRv
    obtain ⟨τ₂, hτ₂⟩ := exists_valuation_vertex_eq_uniformizer_zpow (L₂ i).toDiscreteSubfieldOver C.t ht₂
    have he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (he₂ a)
    have hy : ∀ a, C.y a ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (hy₂ a)
    have hW : ∀ a, C.W a ∈ Set.range (L i).incl := fun a => mem_range_inclusion_mono (hRam.1 i) (hW₂ a)
    have ht : ∀ s a, ((C.t s a : g.Eb)) ∈ (L i).E := fun s a => subfield_mono (hRam.1 i) (ht₂ s a)
    obtain ⟨C'₀, hsame⟩ := hDn p kk g (K i) (L i) R (hF i) hRv hP C he hy hW ht
    choose ys hys using hy
    choose Ws hWs using hW
    have hϖ : (L i).ϖ ^ c = (L₂ i).ϖ := by
      have := hRam.2.2.1; rw [← hRam.2.1 i, ← hL2 i] at this; exact this
    have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
      rw [hτ₂ s a]
      show g.vE (L₂ i).ϖ ^ τ₂ s a = _
      rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
    let C' := levelLogCoord (L i) C he ht ys hys Ws hWs C'₀ hsame
    obtain ⟨E, hcc⟩ := hCC p kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
    have hT := hO.2.1 (cellAt i R)
    have hω := hO.2.2.1 (cellAt i R)
    have hFull := Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata.isFullDimensional_of_isStrataComplex hS (cellAt i R)
    have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L i).restrictSubalgebra R) := isPt s.var hS𝒳
    have hdn := restrictSet_eq_span_idealExponents_monomials hFF (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ
      (fun f₀ hf₀ => exists_isUnitIn_div_levelTerm_of_mem_monomials (L i) C he ht hτ ys hys Ws hWs C'₀ hsame
        (hl.monomialEqUnitMulTerm (L i).toDiscreteSubfieldOver) hpt f₀ hf₀)
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      (fun m hm m' hm' => ((hS.2.2.2.2.2.1 i R hRV hRv).1 m hm m' hm').2) (𝔨 i R) ((hI i R hRV).2 hRv)
    have hlt : ∀ a : Fin (C.r + 1) → ℤ, monomialSubfieldUniformizer (L i) (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) a = ((∏ j, levelCoordsOfMemRange (L i) C.e he j ^ a j : (L i).FormFieldˣ) : (L i).FormField) := fun a => by
      rw [monomialSubfieldUniformizer_eq_monomialTerm]; exact (termOfMemRange_eq_monomialTerm (L i) C.e he a).symm
    have hJR : 𝔍 ((L i).restrictSubalgebra R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R)
        {f | ∃ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = monomialSubfieldUniformizer (L i) (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) a} := by
      rw [((hD.1 R hRV).2).trans hdn]
      congr 1; ext f
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (hlt a).symm⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, hlt a⟩
    have hQeq : dualConeMonoid E c (Vc (cellAt i R)) = levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
      ext a
      exact ((hcc.2.2 (powExponent c a)).symm.trans (mem_levelMonoid_natCast_mul_iff τ₂ c a).symm)
    exact isSemistableAtLevel_normalizedBlowup_of_levelProperties hl s.var h𝔍 hS𝒳 hpt C' (fun s a => (c : ℤ) * τ₂ s a) (valuation_levelVertices (L i) C.t ht hτ)
      (idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k) (exponentsAttainingOnMaximalCone E c (T (cellAt i R)) (ω (cellAt i R)) k) (exponentsAttainingOnMaximalCone_subset_idealExponents _ _ _ _ _) hJR
      (hQeq ▸ exists_nsmul_sub_mem_dualConeMonoid_of_mem_idealExponents E hcc.1 hT hFull hO.1 hω k) (hQeq ▸ exists_addEquiv_nonneg_of_mem_exponentsAttaining E hcc.1 hT hFull hO.1 hω k) S' hS' hS'pt hdom.1 hv

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
