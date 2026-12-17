import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LeastLocalSubalgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

section
variable {σ σ' : Type} (e : σ ≃ σ')

theorem coeff_rename_equivMapDomain (F : MvPowerSeries σ K') (d : σ' →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext j
    obtain ⟨a, rfl⟩ := e.surjective j
    rw [show e a = e.toEmbedding a from rfl, Finsupp.embDomain_apply_self]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_rename_iff (S : Set K') (F : MvPowerSeries σ K') :
    HasCoeffsIn S (rename e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    rwa [coeff_rename_equivMapDomain, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm,
      Finsupp.equivMapDomain_refl] at this
  · intro h d
    rw [coeff_rename_equivMapDomain]
    exact h _

theorem constantCoeff_rename (F : MvPowerSeries σ K') :
    constantCoeff (rename e F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rename_equivMapDomain,
    ← coeff_zero_eq_constantCoeff_apply]
  congr 1

theorem rename_symm_rename (F : MvPowerSeries σ K') : rename e.symm (rename e F) = F := by
  show (renameEquiv K' e).symm (renameEquiv K' e F) = F
  exact AlgEquiv.symm_apply_apply _ _

end

noncomputable def renameUnitToFinOne : MvPowerSeries Unit K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 1) K' :=
  (rename (R := K') (finOneEquiv.symm : Unit → Fin 1)).restrictScalars (⊥ : Subfield k)

theorem renameUnitToFinOne_apply (F : MvPowerSeries Unit K') :
    renameUnitToFinOne (k := k) F = rename (finOneEquiv.symm : Unit → Fin 1) F := rfl

noncomputable def compRenameFinOne (τ' : PowerSeriesHom k K' Unit) : PowerSeriesHom k K' (Fin 1) := renameUnitToFinOne.comp τ'

theorem compRenameFinOne_apply (τ' : PowerSeriesHom k K' Unit) (f : K') :
    compRenameFinOne τ' f = rename (finOneEquiv.symm : Unit → Fin 1) (τ' f) := rfl

theorem compRenameFinOne_eq_C_of_eq_C (τ' : PowerSeriesHom k K' Unit) {x : K'} (h : τ' x = C x) : compRenameFinOne τ' x = C x := by
  rw [compRenameFinOne_apply, h, rename_C]

theorem compRenameFinOne_eq_C_mul_one_add_X (τ' : PowerSeriesHom k K' Unit) {x : K'} (h : τ' x = C x * (1 + X ())) :
    compRenameFinOne τ' x = C x * (1 + X 0) := by
  rw [compRenameFinOne_apply, h, map_mul, map_add, map_one, rename_C, rename_X]
  rfl

theorem preserves_compRenameFinOne_iff (τ' : PowerSeriesHom k K' Unit) (R : Subalgebra k K') :
    Preserves (compRenameFinOne τ') R ↔ Preserves τ' R := by
  unfold Preserves
  simp only [compRenameFinOne_apply, hasCoeffsIn_rename_iff]

theorem isUnitMultiple_compRenameFinOne_iff (τ' : PowerSeriesHom k K' Unit) (R : Subalgebra k K') (m : K') :
    IsUnitMultiple R (compRenameFinOne τ') m ↔ IsUnitMultiple R τ' m := by
  constructor
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv u, (hasCoeffsIn_rename_iff _ _ _).2 hu,
      by rw [constantCoeff_rename, hu1], ?_⟩
    have := congrArg (rename (R := K') finOneEquiv) he
    rw [compRenameFinOne_apply, map_mul, rename_C] at this
    rw [← this]
    exact (rename_symm_rename finOneEquiv.symm (τ' m)).symm
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv.symm u, (hasCoeffsIn_rename_iff _ _ _).2 hu,
      by rw [constantCoeff_rename, hu1], ?_⟩
    rw [compRenameFinOne_apply, he, map_mul, rename_C]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
