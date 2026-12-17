import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CoherenceCriterion
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.CellChart

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk]

theorem exists_logCoord_triangulationIdeal_eq_span_monomials [IsAlgClosed kk] [CharZero kk] (hCC : ExistsCellChartOverAllGrounds.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (g : RankOneBase kk) [CharZero g.Eb] (hLL : PropertiesAtAllLevels g)
    {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} (hF : ∀ i, IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R)
    {L₂₀ : DiscreteSubfield g} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ} {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : DiscreteSubfield g} {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hL2 : ∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hRam : IsRamifiedLevel L₂₀ L₂ c L₀ L) (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k)
    (i : Fin h) (s : FormModel (L i) (V i)) (hsp : s.VerticalPointsBijective) {R : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : IsVertical g R) :
    ∃ (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g (K i) R)) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
      (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ)),
      E (Pi.single (Fin.last C.r) 1) = ℓ (cellAt i R) ∧
      concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R = (L i).extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R)
        {f | ∃ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = ((∏ j, levelCoordsOfMemRange (L i) C.e he j ^ a j : (L i).FormFieldˣ) : (L i).FormField)}) ∧
      (L i).restrictSet (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R)
        {f | ∃ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, f = ((∏ j, levelCoordsOfMemRange (L i) C.e he j ^ a j : (L i).FormFieldˣ) : (L i).FormField)} := by
  classical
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
  have hT := hO.2.1 (cellAt i R)
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L i).restrictSubalgebra R) := by
    obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.exists_isAffineChart_mem_spec s.var (s.sub R hRV)
    exact ⟨A, hA, hRA⟩
  have hI := isConcaveFunctionIdeal_concaveFunctionIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
  have hC' := fun f₀ hf₀ => exists_isUnitIn_div_levelTerm_of_mem_monomials (L i) C he ht hτ ys hys Ws hWs C' hC's
    (LogChartAxioms.monomialEqUnitMulTerm (L i).valuation (hLL.openE (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) hpt f₀ hf₀
  have hev := fun m hm m' hm' => ((hS.2.2.2.2.2.1 i R hRV hRv).1 m hm m' hm').2
  refine ⟨C, he, E, hcc.1, ?_, ?_⟩
  · exact eq_extendIdeal_span_idealExponents_monomials (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ hC'
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      hev _ ((hI R hRV).2 hRv)
  · exact restrictSet_eq_span_idealExponents_monomials hFF (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ hC'
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      hev _ ((hI R hRV).2 hRv)

theorem triangulationIdeal_eq_up_modelIdeal [IsAlgClosed kk] [CharZero kk] (hCC : ExistsCellChartOverAllGrounds.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (g : RankOneBase kk) [CharZero g.Eb] (hLL : PropertiesAtAllLevels g)
    {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} (hF : ∀ i, IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R)
    {L₂₀ : DiscreteSubfield g} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ} {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : DiscreteSubfield g} {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hL2 : ∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hRam : IsRamifiedLevel L₂₀ L₂ c L₀ L) (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k)
    (i : Fin h) (s : FormModel (L i) (V i)) (hsp : s.VerticalPointsBijective) :
    ∀ R ∈ V i, concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R =
      (L i).extendIdeal R (levelIdealOfVertical (L i) (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)) ((L i).restrictSubalgebra R)) := by
  intro R hRV
  by_cases hv : IsVertical g R
  · rw [levelIdealOfVertical_restrictSubalgebra_of_isVertical (L i) _ hsp.1 hRV hv]
    obtain ⟨C, he, E, -, h1, h2⟩ := exists_logCoord_triangulationIdeal_eq_span_monomials hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp hRV hv
    rw [h2, ← h1]
  · have hne : ¬ ∃ R' ∈ V i, IsVertical g R' ∧ (L i).restrictSubalgebra R = (L i).restrictSubalgebra R' := by
      rintro ⟨R', -, hv', he⟩
      exact (uniformizerForm_mem_nonunitsIn_of_isVertical (L i) hv').2 (he ▸ isUnitIn_uniformizerForm_of_not_isVertical (L i) hv)
    rw [levelIdealOfVertical_apply_of_not_isVertical (L i) _ hne, extendIdeal_restrictSubalgebra_self]
    simp only [concaveFunctionIdeal, if_neg hv]

theorem cosupportIn_specialFiber_modelIdeal_triangulationIdeal [IsAlgClosed kk] [CharZero kk] (hCC : ExistsCellChartOverAllGrounds.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (g : RankOneBase kk) [CharZero g.Eb] (hLL : PropertiesAtAllLevels g)
    {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} (hF : ∀ i, IsFunctionField g (K i)) (hV : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i))
    (hG : ∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R)
    {L₂₀ : DiscreteSubfield g} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ} {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)}
    {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L₀ : DiscreteSubfield g} {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hL2 : ∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hRam : IsRamifiedLevel L₂₀ L₂ c L₀ L) (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k)
    (i : Fin h) (s : FormModel (L i) (V i)) (hsp : s.VerticalPointsBijective) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 (levelIdealOfVertical (L i) (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i))) (L i).uniformizerIdeal := by
  classical
  intro S hSX x hx
  have hpS : (L i).uniformizerForm ∈ S := uniformizerForm_mem (L i) S
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hxS : a • (L i).uniformizerForm ∈ S := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact S.mul_mem a.2 hpS
  by_cases hv : ∃ R ∈ V i, IsVertical g R ∧ S = (L i).restrictSubalgebra R
  · obtain ⟨R, hRV, hRv, rfl⟩ := hv
    rw [levelIdealOfVertical_restrictSubalgebra_of_isVertical (L i) _ hsp.1 hRV hRv]
    obtain ⟨C, he, E, hℓ, -, h2⟩ := exists_logCoord_triangulationIdeal_eq_span_monomials hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp hRV hRv
    rw [h2]
    obtain ⟨N, hN⟩ := exists_nsmul_single_last_mem_idealExponents E hℓ (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
    refine ⟨hxS, N, ?_⟩
    rw [span_idem, smul_pow]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hN, ?_⟩)
    exact (prod_coordsOfMemRange_zpow_single_last (L i) C.e he N).symm
  · rw [levelIdealOfVertical_apply_of_not_isVertical (L i) _ hv]
    exact ⟨hxS, 1, by rw [pow_one]; exact mem_span_coe_of_mem S hxS⟩

end
end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
