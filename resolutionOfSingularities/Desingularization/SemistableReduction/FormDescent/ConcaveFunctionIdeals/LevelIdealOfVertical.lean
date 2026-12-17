import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CoherentLevelIdeal
import Desingularization.SemistableReduction.LevelModels.RationalCones.IdealExponentsDualCone
import Desingularization.SemistableReduction.LevelModels.RationalCones.RationalCone
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CellCharts
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.FormMonomials
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspace
import Mathlib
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

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem levelIdealOfVertical_restrictSubalgebra_of_isVertical (L : FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    (hlev : ∀ R ∈ V, IsVertical g R → IsPointDefinedOverForm L R) {R : Subalgebra g.vE.integer K} (hR : R ∈ V) (hv : IsVertical g R) :
    levelIdealOfVertical L V kI (L.restrictSubalgebra R) = L.restrictSet (kI R) := by
  classical
  have h : ∃ R' ∈ V, IsVertical g R' ∧ L.restrictSubalgebra R = L.restrictSubalgebra R' := ⟨R, hR, hv, rfl⟩
  simp only [levelIdealOfVertical, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have : h.choose = R := by
    generalize h.choose = R' at h1 h2 h3
    rw [hlev R' h1 h2, hlev R hR hv, h3]
  rw [this]

theorem levelIdealOfVertical_eq_of_not_exists_vertical (L : FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra L.valuation.integer L.FormField}
    (h : ¬ ∃ R ∈ V, IsVertical g R ∧ S = L.restrictSubalgebra R) : levelIdealOfVertical L V kI S = (S : Set L.FormField) := by
  classical
  simp only [levelIdealOfVertical, dif_neg h]

theorem uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : IsVertical g R) : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
  refine ⟨?_, ?_⟩
  · show L.incl L.uniformizerForm ∈ R
    rw [inclusion_uniformizerForm_eq_algebraMap]; exact algebraMap_mem_subalgebra_of_valuation_le_one g R _ L.lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
      have : L.incl (L.uniformizerForm)⁻¹ ∈ R := hinv
      rwa [map_inv₀, inclusion_uniformizerForm_eq_algebraMap] at this
    obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_ground_uniformizer_mul
    apply hv.2
    refine ⟨hv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
      have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
      have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
        rw [← map_pow, hN, map_mul]
      rw [inv_pow, h2]
      have he0 : algebraMap g.Eb K e ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
      field_simp
    rw [h1]
    exact R.mul_mem (algebraMap_mem_subalgebra_of_valuation_le_one g R e he) (R.pow_mem hinv' N)

theorem isUnitIn_uniformizerForm_of_not_isVertical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : ¬ IsVertical g R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) L.uniformizerForm := by
  have hπR : algebraMap g.Eb K g.π ∈ R := algebraMap_mem_subalgebra_of_valuation_le_one g R _ g.π_lt.le
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h; exact hv ⟨hπR, h⟩
  obtain ⟨y, hy, hπ⟩ := exists_ground_uniformizer_eq_uniformizer_mul L.toDiscreteSubfieldOver
  apply isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion
  rw [inclusion_uniformizerForm_eq_algebraMap]
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  refine ⟨algebraMap_mem_subalgebra_of_valuation_le_one g R _ L.lt.le, hϖ, ?_⟩
  have : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [show g.π = L.ϖ * y from hπ, map_mul]
    have hy0 : algebraMap g.Eb K y ≠ 0 := by
      intro h0; apply hU.2.1; rw [show g.π = L.ϖ * y from hπ, map_mul, h0, mul_zero]
    field_simp
  rw [this]; exact R.mul_mem (algebraMap_mem_subalgebra_of_valuation_le_one g R y hy) hU.2.2
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk]

theorem exists_logCoordinates_concaveFunctionIdeal_eq_span (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (g : RankOneBase kk) (hLL : LevelPropertiesOfDiscrete g)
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
    have := hRam.2.2.1; rw [← hRam.2.1 i, ← hL2 i] at this; exact this
  have hτ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L i).ϖ ^ ((c : ℤ) * τ₂ s a) := fun s a => by
    rw [hτ₂ s a]
    show g.vE (L₂ i).ϖ ^ τ₂ s a = _
    rw [← hϖ, map_pow, ← zpow_natCast, ← zpow_mul]
  have ht : ∀ s a, ((C.t s a : g.Eb)) ∈ (L i).E := fun s a => (hRam.1 i).1 (ht₂ s a)
  obtain ⟨C', hC's⟩ := hCD p kk g (K i) (L i) R (hF i) hRv hP C he (fun a => ⟨ys a, hys a⟩) (fun a => ⟨Ws a, hWs a⟩) ht
  obtain ⟨E, hcc⟩ := hCC p kk g h K V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  have hT := hO.2.1 (cellAt i R)
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L i).restrictSubalgebra R) := by
    obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.exists_isAffineChart_mem_spec s.var (s.sub R hRV)
    exact ⟨A, hA, hRA⟩
  have hI := isConcaveFunctionIdeal_concaveFunctionIdeal g (V i) (L₂ i) (L i) T ω c k (cellAt i) (ev i)
  have hC' := fun f₀ hf₀ => exists_isUnitIn_div_levelTerm_of_mem_monomials (L i) C he ht hτ ys hys Ws hWs C' hC's
    (ValuedFieldAxioms.monomialEqUnitMulTerm (L i).valuation (hLL.valuedFieldFoundations (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) hpt f₀ hf₀
  have hev := fun m hm m' hm' => ((hS.2.2.2.2.2.1 i R hRV hRv).1 m hm m' hm').2
  refine ⟨C, he, E, hcc.1, ?_, ?_⟩
  · exact eq_extendIdeal_span_idealExponents_monomials (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ hC'
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      hev _ ((hI R hRV).2 hRv)
  · exact restrictSet_eq_span_idealExponents_monomials hFF (L₂ i) (L i) c hϖ R hRv hP C he₂ he τ₂ hτ₂ hτ hC'
      (Vc (cellAt i R)) (ℓ (cellAt i R)) (T (cellAt i R)) (ω (cellAt i R)) k (ev i (cellAt i R)) E hcc hT (hk (cellAt i R))
      hev _ ((hI R hRV).2 hRv)
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem powMonomialClass_single_last {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) :
    powMonomialClass E c (Pi.single (Fin.last r₀) 1) = E (Pi.single (Fin.last r₀) 1) := by
  show E (powExponent c _) = _
  congr 1
  funext j
  by_cases hj : j = Fin.last r₀
  · subst hj; simp [powExponent]
  · simp [powExponent, hj, Pi.single_apply]

theorem exists_nsmul_single_last_mem_idealExponents {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) {Vc : Finset (Fin r → ℤ)}
    {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ} {T : Finset (Finset (Fin r → ℤ))} (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    (hT : IsUnimodularTriangulation Vc ℓ c T) (ω : (Fin r → ℤ) → ℤ) (k : ℕ) :
    ∃ N : ℕ, N • (Pi.single (Fin.last r₀) (1 : ℤ) : Fin (r₀ + 1) → ℤ) ∈ idealExponents E c T ω k := by
  classical
  refine ⟨(T.biUnion id).sup fun w => (ω w + k).toNat, fun t ht w hw => ?_⟩
  have hN : (ω w + k).toNat ≤ (T.biUnion id).sup fun w => (ω w + k).toNat :=
    Finset.le_sup (f := fun w => (ω w + k).toNat) (Finset.mem_biUnion.2 ⟨t, ht, hw⟩)
  set N := (T.biUnion id).sup fun w => (ω w + k).toNat
  rw [map_nsmul, AddMonoidHom.nsmul_apply, _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.powMonomialClass_single_last, hℓ, ((hT.2.1 t ht).2.1 w hw), nsmul_eq_mul]
  have h1 : ω w + k ≤ (N : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hN)
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  push_cast
  nlinarith

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem extendIdeal_restrictSubalgebra_self (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.extendIdeal R (L.restrictSubalgebra R : Set L.FormField) = (R : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold FunctionFieldFormOver.extendIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hy
    | zero => exact R.zero_mem
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx
  · intro x hx
    unfold FunctionFieldFormOver.extendIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    have h1 : (1 : K) ∈ L.incl '' (L.restrictSubalgebra R : Set L.FormField) := ⟨1, (L.restrictSubalgebra R).one_mem, map_one _⟩
    have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem concaveFunctionIdeal_eq_extendIdeal_levelIdealOfVertical (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (g : RankOneBase kk) (hLL : LevelPropertiesOfDiscrete g)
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
  · rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.levelIdealOfVertical_restrictSubalgebra_of_isVertical (L i) _ hsp.1 hRV hv]
    obtain ⟨C, he, E, -, h1, h2⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_logCoordinates_concaveFunctionIdeal_eq_span p hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp hRV hv
    rw [h2, ← h1]
  · have hne : ¬ ∃ R' ∈ V i, IsVertical g R' ∧ (L i).restrictSubalgebra R = (L i).restrictSubalgebra R' := by
      rintro ⟨R', -, hv', he⟩
      exact (uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical (L i) hv').2 (he ▸ _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isUnitIn_uniformizerForm_of_not_isVertical (L i) hv)
    rw [levelIdealOfVertical_eq_of_not_exists_vertical (L i) _ hne, _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.extendIdeal_restrictSubalgebra_self]
    simp only [concaveFunctionIdeal, if_neg hv]
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk]

theorem span_span {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) (X : Set K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S X) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S X := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq]

theorem mem_span_coe_of_mem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) {x : K} (hx : x ∈ S) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (S : Set K) :=
  Submodule.subset_span hx

theorem isCosupportedIn_levelIdealOfVertical_concaveFunctionIdeal (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (g : RankOneBase kk) (hLL : LevelPropertiesOfDiscrete g)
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
  have hpS : (L i).uniformizerForm ∈ S := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerForm_mem (L i) S
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hxS : a • (L i).uniformizerForm ∈ S := by rw [Subalgebra.smul_def, smul_eq_mul]; exact S.mul_mem a.2 hpS
  by_cases hv : ∃ R ∈ V i, IsVertical g R ∧ S = (L i).restrictSubalgebra R
  · obtain ⟨R, hRV, hRv, rfl⟩ := hv
    rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.levelIdealOfVertical_restrictSubalgebra_of_isVertical (L i) _ hsp.1 hRV hRv]
    obtain ⟨C, he, E, hℓ, -, h2⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_logCoordinates_concaveFunctionIdeal_eq_span p hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp hRV hRv
    rw [h2]
    obtain ⟨N, hN⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.exists_nsmul_single_last_mem_idealExponents E hℓ (hO.2.1 (cellAt i R)) (ω (cellAt i R)) k
    refine ⟨hxS, N, ?_⟩
    rw [span_span, smul_pow]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hN, ?_⟩)
    exact (prod_coordsOfMemRange_zpow_single_last (L i) C.e he N).symm
  · rw [levelIdealOfVertical_eq_of_not_exists_vertical (L i) _ hv]
    exact ⟨hxS, 1, by rw [pow_one]; exact _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mem_span_coe_of_mem S hxS⟩
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
