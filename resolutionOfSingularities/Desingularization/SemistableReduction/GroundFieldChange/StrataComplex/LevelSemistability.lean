import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UnimodularTriangulation
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.GoodLevelNeighborhood
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.SemistableLevel
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CellChart

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem levelSemistable_of_idealCoherent (hIC : IdealCoherenceOverAllGrounds.{u}) (hCC : ExistsCellChartOverAllGrounds.{u}) (hDn : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (hPts : FormModelVerticalPointsBijective.{u})
    (hLib : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g) :
    ExistsSemistableLevelOverAllGrounds.{u} := by
  intro kk _ _ _ g _ hR h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  classical
  have hl := hLib kk g
  have huniq := isUnimodularConcaveTriangulation_unique (hI i) (isConcaveFunctionIdeal_concaveFunctionIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i))
  refine ⟨?_, fun s 𝔍 h𝔍 hD S' hS' hv => ?_⟩
  · intro A hA hAL hAV
    obtain ⟨S, hSf, hSA, hgen⟩ := (hIC kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i).2
      A hA hAL hAV
    exact ⟨S, hSf, hSA, fun R hRA => by rw [huniq R (hAV hRA)]; exact hgen R hRA⟩
  · have hVr := hl.varietyProperties (L i).toDiscreteSubfieldOver
    have hN := hl.normalizedBlowupProperties (L i).toDiscreteSubfieldOver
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
    obtain ⟨C'₀, hsame⟩ := hDn kk g (K i) (L i) R (hF i) hRv hP C he hy hW ht
    choose ys hys using hy
    choose Ws hWs using hW
    have hϖ : (L i).ϖ ^ c = (L₂ i).ϖ := by
      have := hRam.2.2.1; rw [← hRam.2.1 i, ← hL2 i] at this; exact this
    have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
      rw [hτ₂ s a]
      show g.vE (L₂ i).ϖ ^ τ₂ s a = _
      rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
    let C' := levelLogCoord (L i) C he ht ys hys Ws hWs C'₀ hsame
    obtain ⟨E, hcc⟩ := hCC kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
    have hT := hO.2.1 (cellAt i R)
    have hω := hO.2.2.1 (cellAt i R)
    have hFull := Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata.isFullDimensional_of_isStrataComplex hS (cellAt i R)
    have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L i).restrictSubalgebra R) := isPt s.var hS𝒳
    have hdn := restrictSet_eq_span_idealExponents_monomials hFF (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ
      (fun f₀ hf₀ => exists_isUnitIn_div_levelTerm_of_mem_monomials (L i) C he ht hτ ys hys Ws hWs C'₀ hsame
        (LogChartAxioms.monomialEqUnitMulTerm (L i).valuation (hl.openE (L i).toDiscreteSubfieldOver) (hl.inf (L i).toDiscreteSubfieldOver)) hpt f₀ hf₀)
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      (fun m hm m' hm' => ((hS.2.2.2.2.2.1 i R hRV hRv).1 m hm m' hm').2) (𝔨 i R) ((hI i R hRV).2 hRv)
    have hlt : ∀ a : Fin (C.r + 1) → ℤ, monomialWithLevelUniformizer (L i) (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) a = ((∏ j, levelCoordsOfMemRange (L i) C.e he j ^ a j : (L i).FormFieldˣ) : (L i).FormField) := fun a => by
      rw [monomialWithLevelUniformizer_eq_monomialTerm]; exact (termOfMemRange_eq_monomialTerm (L i) C.e he a).symm
    have hJR : 𝔍 ((L i).restrictSubalgebra R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R)
        {f | ∃ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = monomialWithLevelUniformizer (L i) (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) a} := by
      rw [((hD.1 R hRV).2).trans hdn]
      congr 1; ext f
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (hlt a).symm⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, hlt a⟩
    have hQeq : dualConeMonoid E c (Vc (cellAt i R)) = levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
      ext a
      exact ((hcc.2.2 (powExponent c a)).symm.trans (mem_levelMonoid_natCast_mul_iff τ₂ c a).symm)
    exact isSemistableAt_of_mem_blowup hl s.var h𝔍 hS𝒳 hpt C' (fun s a => (c : ℤ) * τ₂ s a) (valuation_levelVertices (L i) C.t ht hτ)
      (idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k) (exponentsAttainingOnMaximalCone E c (T (cellAt i R)) (ω (cellAt i R)) k) (exponentsAttainingOnMaximalCone_subset_idealExponents _ _ _ _ _) hJR
      (hQeq ▸ exists_nsmul_sub_mem_dualConeMonoid_of_mem_idealExponents E hcc.1 hT hFull hO.1 hω k) (hQeq ▸ exists_addEquiv_nonneg_of_mem_exponentsAttaining E hcc.1 hT hFull hO.1 hω k) S' hS' hS'pt hdom.1 hv

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
