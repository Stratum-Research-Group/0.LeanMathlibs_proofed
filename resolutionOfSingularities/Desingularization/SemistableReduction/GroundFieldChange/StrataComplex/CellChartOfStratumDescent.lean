import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartLogCoordinates
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CellChart
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.StratumDescentOfGoodLevel

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_lattice_monomial_unit_quotient_at_stratum [IsAlgClosed kk] [CharZero kk] [CharZero g.Eb] (hLib : PropertiesAtAllLevels g) (hCD : LogCoordDescendsToLevel.{u})
    (L₂ : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : IsFunctionField g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L₂ R) (hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (L₂.restrictSubalgebra R)) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R))
    (he₂ : ∀ i, (C.e i : K) ∈ Set.range L₂.incl) (hy : ∀ i, C.y i ∈ Set.range L₂.incl) (hW : ∀ i, C.W i ∈ Set.range L₂.incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i) (hSD : StratumDescends L₂ R) :
    (∀ x ∈ levelMonomials L₂ (stratum g R), ∃ b ∈ levelMonoid τ₂,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R) (x / L₂.incl ((∏ i, levelCoordsOfMemRange L₂ C.e he₂ i ^ b i : L₂.FormFieldˣ) : L₂.FormField))) ∧
    (∀ x : Fin (C.r + 1) → ℤ,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R) (L₂.incl ((∏ i, levelCoordsOfMemRange L₂ C.e he₂ i ^ x i : L₂.FormFieldˣ) : L₂.FormField)) → x = 0) := by
  classical
  have hO := hLib.openE L₂.toDiscreteSubfieldOver
  have hΛ := hLib.inf L₂.toDiscreteSubfieldOver
  have hB := LogChartAxioms.specLocalizationProperties L₂.valuation hO hΛ
  have hCE := LogChartAxioms.chartExponentMemUnitFaceGroup L₂.valuation hO hΛ
  obtain ⟨η, hηspec, -, hunits, -, hdn, -⟩ := hSD
  let C₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R) := restrictLogCoordinates C (verticesInValuedField L₂ τ₂) (fun s i => by rw [valuation_vertices, hτ₂])
  have ht₁ : ∀ s a, ((C₁.t s a : g.Eb)) ∈ L₂.E := vertices_mem_valuedField L₂ τ₂
  have hτ₁ : ∀ s i, g.vE (C₁.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i := valuation_vertices L₂ τ₂
  obtain ⟨C', hsame⟩ := hCD kk g K L₂ R hF hV hP C₁ he₂ hy hW ht₁
  choose ys hys using hy
  choose Ws hWs using hW
  have htv := valuation_levelVertices L₂ C₁.t ht₁ hτ₁
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  obtain ⟨s, hsA₀, hsU, a₀, hLC⟩ := exists_isLogChart_away_uniformizerIdeal L₂ C₁ he₂ ht₁ ys hys Ws hWs C' hsame (LogChartAxioms.logChartNearGoodPoint L₂.valuation hO hΛ) A₀ hA₀ hRA₀
  have hA := hB.away_chart hA₀ hsA₀ hsU.2.1
  have hRA : L₂.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ s) := by rw [hA.2]; exact ⟨hRA₀, hsU⟩
  have hηA : η ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A₀ s) := hB.trans hRA hηspec
  have hηpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint η := ⟨_, hA.1, hηA⟩
  have hsingle : levelTermOfMemRange L₂ C.e he₂ (Pi.single (Fin.last C.r) 1) = L₂.uniformizerForm := by
    have h1 := prod_coordsOfMemRange_zpow_single_last L₂ C.e he₂ 1
    rwa [one_smul, pow_one] at h1
  have hs0 : (Pi.single (Fin.last C.r) 1 : Fin (C.r + 1) → ℤ) ≠ 0 := fun h0 => by
    have := congrFun h0 (Fin.last C.r); simp at this
  have hpN : L₂.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L₂.restrictSubalgebra R) :=
    hsingle ▸ prod_coordsOfMemRange_zpow_mem_nonunitsIn_of_ne_zero L₂ R hV C he₂ τ₂ hτ₂ _ (single_last_mem_levelMonoid τ₂) hs0
  have hpM : L₂.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L₂.uniformizerIdeal (L₂.restrictSubalgebra R) :=
    hsingle ▸ (inclusion_mem_monomials_iff L₂ R _).1 (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials L₂ R hV C he₂ τ₂ hτ₂ _ (single_last_mem_levelMonoid τ₂)).1
  have hv : L₂.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn η := ⟨uniformizerForm_mem L₂ η, fun hu => hpN.2 ((hunits _ hpM).1 hu)⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨hmM, m₀, rfl⟩
    have h0 : m₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L₂.uniformizerIdeal η := hdn ▸ (inclusion_mem_monomials_iff L₂ (stratum g R) m₀).1 hmM
    obtain ⟨C'', τ'', φ, hτ'', -, -, hCQ, -, hφu⟩ :=
      exists_logCoordinates_levelTerm L₂ _ htv hLC (LogChartAxioms.pointsOfLogChartGood L₂.valuation hO hΛ) hCE hηA hv
    obtain ⟨⟨c, a⟩, hq, hc, hU⟩ := LogChartAxioms.monomialEqUnitMulTerm L₂.valuation hO hΛ L₂.FormField L₂.uniformizerIdeal η hηpt C'' m₀ h0
    obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L₂ hc
    have ha'' : (Fin.snoc a n : Fin (C''.r + 1) → ℤ) ∈ levelMonoid τ'' := (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L₂ hτ'' hn a).1 hq
    obtain ⟨(q : Fin (C.r + 1) → ℤ), hq', hφq⟩ := AddSubmonoid.mem_map.1 ((hCQ _).1 ha'')
    refine ⟨q, hq', ?_⟩
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn η (m₀ / levelTermOfMemRange L₂ C.e he₂ q) := by
      have hu := isUnitIn_algebraMap_div_uniformizer_zpow L₂ η hn
      have h2 := isUnitIn_mul (isUnitIn_mul hU hu) (isUnitIn_inv (hφu q))
      rw [hφq] at h2
      have hne1 : levelTerm L₂ C''.e (Fin.snoc a n) ≠ 0 := levelTerm_ne_zero _ _ _
      have hne2 : levelTerm L₂ (fun i => levelCoordsOfMemRange L₂ C.e he₂ (Fin.castSucc i)) q ≠ 0 := levelTerm_ne_zero _ _ _
      have hne3 := hu.2.1
      rw [termOfMemRange_eq_formTerm]
      have e1 : m₀ / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C''.e (c, a) * algebraMap L₂.E L₂.FormField (c / L₂.subfieldUniformizer ^ n) *
          (levelTerm L₂ (fun i => levelCoordsOfMemRange L₂ C.e he₂ (Fin.castSucc i)) q / levelTerm L₂ C''.e (Fin.snoc a n))⁻¹ =
          m₀ / levelTerm L₂ (fun i => levelCoordsOfMemRange L₂ C.e he₂ (Fin.castSucc i)) q := by
        rw [monomialTerm_eq_algebraMap_mul_levelTerm L₂ C''.e c a n]
        field_simp
      exact e1 ▸ h2
    have h3 := isUnitIn_inclusion_of_isUnitIn_restrict L₂ (stratum g R) (hdn.symm ▸ h1)
    rwa [map_div₀] at h3
  · intro x hx
    have hxη : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn η (levelTermOfMemRange L₂ C.e he₂ x) := hdn ▸ isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion L₂ (stratum g R) hx
    rw [termOfMemRange_eq_formTerm] at hxη
    have hcl := mem_closure_of_isUnitIn_levelTerm L₂ _ htv hLC hCE hηA hxη
    have hbot : {b | b ∈ levelMonoid τ₂ ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn η (levelTerm L₂ (fun i => levelCoordsOfMemRange L₂ C.e he₂ (Fin.castSucc i)) b)} ⊆ {0} := by
      rintro b ⟨hb, hbU⟩
      by_contra hb0
      rw [← termOfMemRange_eq_formTerm] at hbU
      have hmono : levelTermOfMemRange L₂ C.e he₂ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L₂.uniformizerIdeal (L₂.restrictSubalgebra R) :=
        (inclusion_mem_monomials_iff L₂ R _).1 (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials L₂ R hV C he₂ τ₂ hτ₂ b hb).1
      exact (prod_coordsOfMemRange_zpow_mem_nonunitsIn_of_ne_zero L₂ R hV C he₂ τ₂ hτ₂ b hb hb0).2 ((hunits _ hmono).1 hbU)
    have h2 := AddSubgroup.closure_mono hbot hcl
    rw [AddSubgroup.closure_singleton_zero] at h2
    exact AddSubgroup.mem_bot.1 h2

end

theorem existsCellChart_of_stratumDescent (hSp : ExistsModelOfCoveredByFormCharts.{u}) (hPt : FormModelVerticalPointsBijective.{u}) (hCD : LogCoordDescendsToLevel.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g)
    (hSD : StratumDescendsOfGoodLevel.{u}) : ExistsCellChartOverAllGrounds.{u} := by
  intro kk _ _ _ g _ h K _ _ V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  obtain ⟨s⟩ := hSp kk g (K i) (L₂ i) (V i) (hV i) (hS.2.1 i).1
  have hP := (hPt kk g (K i) (V i) (L₂ i) s (hV i)).1 R hRV hRv
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L₂ i).restrictSubalgebra R) := isPoint_of_mem_cellChart s.var (s.sub R hRV)
  obtain ⟨hM1, hM2⟩ := exists_lattice_monomial_unit_quotient_at_stratum (hL kk g) hCD (L₂ i) R (hF i) hRv hP hpt C he₂ hy₂ hW₂ τ₂ hτ₂
    (hSD kk g (K i) (L₂ i) R (hF i) hRv hP ((hS.2.1 i).2 R hRV hRv) fun L' hL' =>
      isPoint_of_mem_cellChart (hSp kk g (K i) L' (V i) (hV i) (isCoveredByFormCharts_mono hL' (hS.2.1 i).1)).some.var
        ((hSp kk g (K i) L' (V i) (hV i) (isCoveredByFormCharts_mono hL' (hS.2.1 i).1)).some.sub R hRV))
  obtain ⟨hA, hB, hC, hD⟩ := hS.2.2.2.2.2.1 i R hRV hRv
  exact exists_cellChart (L₂ i) C.e he₂ τ₂ _ _ _ (stratum g R)
    (fun b hb => levelMonomials_subset_stratum (L₂ i) R (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L₂ i) R hRv C he₂ τ₂ hτ₂ b hb)) hA hB hC hD hM1 hM2

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
