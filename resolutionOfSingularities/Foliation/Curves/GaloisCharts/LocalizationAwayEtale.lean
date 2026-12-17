import Foliation.Curves.GaloisCharts.CoarseModelSeparated
import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels

theorem localizationAwayIsEtale : LocalizationAwayIsEtale.{u} := by
  intro k L _ _ _ Dd hfg hfr h hh h0
  let f : Dd := ⟨h, hh⟩
  letI := algebraAwaySubalgebra k Dd h
  haveI hloc : IsLocalization.Away f (awaySubalgebra k Dd h) := isLocalization_awaySubalgebra_base k Dd f h0
  haveI : IsScalarTower k Dd (awaySubalgebra k Dd h) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k Dd := (Subalgebra.fg_iff_finiteType Dd).1 hfg
  haveI : Algebra.FinitePresentation Dd (awaySubalgebra k Dd h) := IsLocalization.Away.finitePresentation f
  haveI : Algebra.FiniteType k (awaySubalgebra k Dd h) := Algebra.FiniteType.trans (S := Dd) inferInstance inferInstance
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 inferInstance, fun x => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
      exact ⟨a, base_le_awaySubalgebra k Dd h ha, b, base_le_awaySubalgebra k Dd h hb, hb0, rfl⟩,
    Subalgebra.inclusion (base_le_awaySubalgebra k Dd h), fun _ => rfl, ?_⟩
  exact Algebra.Etale.of_isLocalizationAway f
