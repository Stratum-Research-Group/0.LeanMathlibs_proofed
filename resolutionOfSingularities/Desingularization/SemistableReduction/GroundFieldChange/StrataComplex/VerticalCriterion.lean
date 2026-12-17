import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.VerticalLevelIdeal
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.TriangulationIdeal

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

def VerticalCriterionOverAllGrounds : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], HasVerticalLevelIdealAt g

section
variable {kk : Type u} [Field kk]

private theorem spanIn_singleton_one {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) :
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

theorem exists_finite_nonzero_generators_modelIdeal_of_pi_isUnit [IsAlgClosed kk] [CharZero kk] {g : RankOneBase kk} [CharZero g.Eb] (hLL : PropertiesAtAllLevels g) {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L V) (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra L.valuation.integer L.FormField}
    (hSX : S ∈ s.𝒳) (hu : L.uniformizerForm ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) :
    ∃ A T, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A (levelIdealOfVertical L V kI) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := hLL.specLocalizationProperties L.toDiscreteSubfieldOver
  obtain ⟨⟨sc, -, -, hch, hcov⟩, -⟩ := s.var
  rw [hcov] at hSX
  obtain ⟨A₀, hA₀, hSA₀⟩ := Set.mem_iUnion₂.1 hSX
  have hpA : L.uniformizerForm ∈ A₀ := uniformizerForm_mem L A₀
  have hp0 : L.uniformizerForm ≠ 0 := fun h0 => L.ne (by
    have := inclusion_uniformizerForm_eq_algebraMap L
    rw [h0, map_zero] at this
    exact (map_eq_zero _).1 this.symm)
  obtain ⟨hA, hspec⟩ := hB.away_chart (hch A₀ hA₀) hpA hp0
  have hUS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm := by
    by_contra h
    exact hu ⟨uniformizerForm_mem L S, h⟩
  refine ⟨_, {1}, hA, by rw [hspec]; exact ⟨hSA₀, hUS⟩, Set.finite_singleton _, ⟨?_, fun S' hS' => ?_⟩, 1, rfl, one_ne_zero⟩
  · rw [Set.singleton_subset_iff]
    exact Subalgebra.one_mem _
  · rw [hspec] at hS'
    have hne : ¬ ∃ R ∈ V, IsVertical g R ∧ S' = L.restrictSubalgebra R := by
      rintro ⟨R, -, hRv, rfl⟩
      exact (uniformizerForm_mem_nonunitsIn_of_isVertical L hRv).2 hS'.2
    rw [levelIdealOfVertical_apply_of_not_isVertical L kI hne, spanIn_singleton_one]

end

theorem modelIdealCoherent_of_modelIdealVertical (hCC : ExistsCellChartOverAllGrounds.{u}) (hCD : LogCoordDescendsToLevel.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) (hSP : FormModelVerticalPointsBijective.{u})
    (hL : ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb], PropertiesAtAllLevels g)
    (hAV : VerticalCriterionOverAllGrounds.{u}) : CoherenceCriterionOverAllGrounds.{u} := by
  intro kk _ _ _ g _ h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s
  have hsp := hSP kk g (K i) (V i) (L i) s (hV i)
  have hLL := hL kk g
  refine ⟨levelIdealOfVertical (L i) (V i) (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)), ?_,
    cosupportIn_specialFiber_modelIdeal_triangulationIdeal hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp,
    triangulationIdeal_eq_up_modelIdeal hCC hCD hFF g hLL hF hV hG hL2 hS hO hRam hk i s hsp⟩
  apply (hLL.idealSheafProperties (L i).toDiscreteSubfieldOver).loc
  intro S hSX
  by_cases hv : (L i).uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S
  · obtain ⟨R, hRV, hRv, rfl⟩ := hsp.2 S hSX hv
    exact hAV kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s R hRV hRv
  · exact exists_finite_nonzero_generators_modelIdeal_of_pi_isUnit hLL (L i) s _ hSX hv

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
