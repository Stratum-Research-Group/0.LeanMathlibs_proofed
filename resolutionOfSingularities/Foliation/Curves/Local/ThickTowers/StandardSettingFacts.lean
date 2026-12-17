import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.ThickTowers.DifferentialForms
import Foliation.Curves.Local.ThickTowers.DifferentialOfAlgebraicElement
import Foliation.Curves.Local.ThickTowers.DerivedChartFacts

universe u

namespace Foliation.Curves.Local.ThickTowers

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem chartFacts_of_std (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : ChartFacts K F := by
  obtain ⟨_e2a, _e2b, _e2c, _e2cN, _e2d, _e2e, _e2f, _e4, _e7, _d1, _l1, _l2, _l3, _l4p, _l4, _l5, _l6,
    l7, _d5, d7, l8, d8, l9, l10, l11, l12, l13, l14, _l15, _l16, _l17, _l18, _l19, _l20, _l21, _l22,
    _bas, _br, _e23, _e28, _nu⟩ := allStatements_of_std K F h
  exact { valuePowSmul_le_iff := d7, truncations_regularLocal := l7, exists_chart_meeting_requirements := l8, exists_chart_eta_lt := d8, eval_dynamic := l9, logDerivations_free := l10,
          taylor_expansion := l11, good_perturbation_invariance := l12, lattice_change_of_chart := l13, monomial_phi_bounds := l14 }

theorem omegaFacts_of_std (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) : DifferentialFormFacts K F := by
  have : CharZero k := h.1.1
  obtain ⟨_e2a, _e2b, _e2c, _e2cN, _e2d, _e2e, _e2f, _e4, _e7, d1, l1, l2, l3, _l4p, _l4, _l5, _l6,
    _l7, _d5, _d7, _l8, _d8, _l9, _l10, _l11, _l12, _l13, _l14, l15, l16, l17, l18, l19, l20, _l21, l22,
    bas, _br, _e23, _e28, _nu⟩ := allStatements_of_std K F h
  exact { valueGroup_facts := d1, residueField_monomial_facts := l1, henselization_completion_facts := l2, breadth_facts := l3, maxThickTower_facts := l15, differentialVal_seminorm := l16, exists_maxThickTower := l17,
          thickTowerDerivation_dualBasis := l18, differentialVal_boundedDifferential_eq_breadth := l19, restrictForm_surjective_facts := l20, orthogonal_of_independent_classes := l22, tower_basic_facts := bas,
          boundedDifferential_mem_span_of_mem_relAlgClosureAdjoin := fun N M S x hx => boundedDifferential_mem_span_boundedDifferential_of_mem_relAlgClosureAdjoin N M S x hx }

theorem chartDerivedFacts_of_std (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) :
    ChartDerivedFacts K F :=
  chartDerivedFacts_of_std_chartFacts K F h (chartFacts_of_std K F h)

end Foliation.Curves.Local.ThickTowers
