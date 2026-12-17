import Desingularization.WeakFactorization.CobordismIdeals.ConditionsWithBoundary
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.WeakFactorization.WeightProductOffLocus
namespace Desingularization.WeakFactorization.CobordismIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable (k : Type u) [Field k]

theorem chamber_swap : ChamberBoundarySwap k := by
  intro K L _ _ _ _ F C D hcoh hinv hsnc hone
  refine ⟨
    { base := C.base, boundary := D, space := C.space, charts := C.charts,
      cover := C.cover, exists_homogeneous_unit := C.exists_homogeneous_unit,
      isVariety_base := C.isVariety_base, isVariety_space := C.isVariety_space,
      invariant_base := C.invariant_base, isIdeal_boundary := hcoh,
      invariant_boundary := hinv, snc_boundary := hsnc,
      exists_degree_one_unit_of_boundary := fun R hR h1 =>
        C.exists_degree_one_unit_of_boundary R hR (hone R hR h1) },
    rfl, rfl, rfl, rfl⟩

theorem wall_swap : WallBoundarySwap k := by
  intro K L _ _ _ _ F Y I π w D Cm Cp hmb hms hmc hmd hpb hps hpc hpd hcoh hinv hsnc hone
    hpull hpull0 hmod
  refine ⟨
    { base := w.base, boundary := D, space := w.space, charts := w.charts,
      minus := Cm, plus := Cp,
      cover := w.cover, isVariety_base := w.isVariety_base,
      isVariety_space := w.isVariety_space, invariant_base := w.invariant_base,
      isIdeal_boundary := hcoh, invariant_boundary := hinv, snc_boundary := hsnc,
      minus_base_eq := hmb.trans w.minus_base_eq, plus_base_eq := hpb.trans w.plus_base_eq,
      minus_boundary_eq := hmd, plus_boundary_eq := hpd,
      boundary_and_unit_of_pull := fun R hR h1 =>
        ⟨(hpull R hR h1).2, (w.boundary_and_unit_of_pull R hR (hpull R hR h1).1).2⟩,
      exists_degree_one_unit_of_boundary := fun R hR h1 =>
        w.exists_degree_one_unit_of_boundary R hR (hone R hR h1),
      weightBound := w.weightBound, weightBound_pos := w.weightBound_pos,
      weightBound_kills := by rw [hmc, hpc]; exact w.weightBound_kills,
      weightBound_side := by rw [hmb, hpb]; exact w.weightBound_side,
      plus_space := hps.trans w.plus_space, minus_space := hms.trans w.minus_space,
      weightIdeal_ne_zero := w.weightIdeal_ne_zero,
      weight_product_off_locus := fun l R0 hR0 h1 =>
        w.weight_product_off_locus l R0 hR0 (hpull0 R0 hR0 h1),
      isModel := hmod _ w.isModel,
      isModel_minus := by rw [hms]; exact hmod _ w.isModel_minus,
      isModel_plus := by rw [hps]; exact hmod _ w.isModel_plus },
    rfl, rfl, rfl, rfl⟩

end Desingularization.WeakFactorization.CobordismIdeals
