import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelIdealOfVertical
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

section
variable {kk : Type u} [Field kk]

def LevelIdealLocallyFinitelyGeneratedAt (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) →
    ∀ (L₂₀ : DiscreteSubfield g) (L₂ : ∀ i, FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (k : ℕ),
      (∀ i, (L₂ i).toDiscreteSubfieldOver = L₂₀) → IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      ∀ i, ∀ s : FormModel (L i) (V i), ∀ R ∈ V i, IsVertical g R →
        ∃ (A : Subalgebra (L i).valuation.integer (L i).FormField) (S : Set (L i).FormField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ (L i).restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ S.Finite ∧
          Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A (levelIdealOfVertical (L i) (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i))) S ∧ ∃ f ∈ S, f ≠ 0
end

def LevelIdealLocallyFinitelyGenerated : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelIdealLocallyFinitelyGeneratedAt g

section
variable {kk : Type u} [Field kk]

private theorem span_one {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S ({1} : Set K) = (S : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro x hx
    have hx' : x = (⟨x, hx⟩ : S) • (1 : K) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem exists_isAffineChart_levelIdealOfVertical_of_isUnit (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] {g : RankOneBase kk} (hLL : LevelPropertiesOfDiscrete g) {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L V) (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra L.valuation.integer L.FormField}
    (hSX : S ∈ s.𝒳) (hu : L.uniformizerForm ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∃ A T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A (levelIdealOfVertical L V kI) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := hLL.specLocalization_properties L.toDiscreteSubfieldOver
  obtain ⟨⟨sc, -, -, hch, hcov⟩, -⟩ := s.var
  rw [hcov] at hSX
  obtain ⟨A₀, hA₀, hSA₀⟩ := Set.mem_iUnion₂.1 hSX
  have hpA : L.uniformizerForm ∈ A₀ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerForm_mem L A₀
  have hp0 : L.uniformizerForm ≠ 0 := fun h0 => L.ne (by
    have hi := inclusion_uniformizerForm_eq_algebraMap L
    rw [h0, map_zero] at hi
    exact (map_eq_zero _).1 hi.symm)
  obtain ⟨hA, hspec⟩ := hB.away_chart (hch A₀ hA₀) hpA hp0
  have hUS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm := by
    by_contra h
    exact hu ⟨_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.uniformizerForm_mem L S, h⟩
  refine ⟨_, {1}, hA, by rw [hspec]; exact ⟨hSA₀, hUS⟩, Set.finite_singleton _, ⟨?_, fun S' hS' => ?_⟩, 1, rfl, one_ne_zero⟩
  · rw [Set.singleton_subset_iff]
    exact Subalgebra.one_mem _
  · rw [hspec] at hS'
    have hne : ¬ ∃ R ∈ V, IsVertical g R ∧ S' = L.restrictSubalgebra R := by
      rintro ⟨R, -, hRv, rfl⟩
      exact (uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical L hRv).2 hS'.2
    rw [levelIdealOfVertical_eq_of_not_exists_vertical L kI hne, span_one]
end

theorem existsCoherentLevelIdeal_of_locallyFinitelyGenerated (hCC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.CellChartExists.{u}) (hCD : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (hVerticalPointsBijective : FormModelVerticalPointsBijective.{u})
    (hL : ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), LevelPropertiesOfDiscrete g)
    (hAV : LevelIdealLocallyFinitelyGenerated.{u}) : ExistsCoherentLevelIdeal.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s
  have hsp := hVerticalPointsBijective kk g (K i) (V i) (L i) s (hV i)
  have hLL := hL p kk g
  refine ⟨levelIdealOfVertical (L i) (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)), ?_,
    _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isCosupportedIn_levelIdealOfVertical_concaveFunctionIdeal p hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp,
    _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.concaveFunctionIdeal_eq_extendIdeal_levelIdealOfVertical p hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp⟩
  apply (hLL.idealSheafProperties (L i).toDiscreteSubfieldOver).loc
  intro S hSX
  by_cases hv : (L i).uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S
  · obtain ⟨R, hRV, hRv, rfl⟩ := hsp.2 S hSX hv
    exact hAV p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s R hRV hRv
  · exact exists_isAffineChart_levelIdealOfVertical_of_isUnit p hLL (L i) s _ hSX hv

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
