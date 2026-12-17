import Desingularization.SemistableReduction.PolydiscInvariance.MinimalCenteredSubalgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TorusLaw
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

section
variable {σ σ' : Type} (e : σ ≃ σ')

theorem coeff_rename_equiv (F : MvPowerSeries σ K') (d : σ' →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext j
    obtain ⟨a, rfl⟩ := e.surjective j
    rw [show e a = e.toEmbedding a from rfl, Finsupp.embDomain_apply_self]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_rename_iff (S : Set K') (F : MvPowerSeries σ K') : HasCoeffsIn S (rename e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    rwa [coeff_rename_equiv, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm,
      Finsupp.equivMapDomain_refl] at this
  · intro h d
    rw [coeff_rename_equiv]
    exact h _

theorem constantCoeff_rename_equiv (F : MvPowerSeries σ K') : constantCoeff (rename e F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rename_equiv, ← coeff_zero_eq_constantCoeff_apply]
  congr 1

theorem rename_symm_rename (F : MvPowerSeries σ K') : rename e.symm (rename e F) = F := by
  show (renameEquiv K' e).symm (renameEquiv K' e F) = F
  exact AlgEquiv.symm_apply_apply _ _

end

noncomputable def renameUnitFinOne : MvPowerSeries Unit K' →ₐ[k] MvPowerSeries (Fin 1) K' :=
  (rename (R := K') (finOneEquiv.symm : Unit → Fin 1)).restrictScalars k

theorem renameUnitFinOne_apply (F : MvPowerSeries Unit K') : renameUnitFinOne (k := k) F = rename (finOneEquiv.symm : Unit → Fin 1) F := rfl

noncomputable def toFinOne (τ' : SeriesAlgHom k K' Unit) : SeriesAlgHom k K' (Fin 1) := renameUnitFinOne.comp τ'

theorem toFinOne_apply (τ' : SeriesAlgHom k K' Unit) (f : K') : toFinOne τ' f = rename (finOneEquiv.symm : Unit → Fin 1) (τ' f) := rfl

theorem coeff_toFinOne (τ' : SeriesAlgHom k K' Unit) (f : K') (d : Fin 1 →₀ ℕ) :
    coeff d (toFinOne τ' f) = coeff (Finsupp.equivMapDomain finOneEquiv d) (τ' f) := by
  rw [toFinOne_apply, coeff_rename_equiv, Equiv.symm_symm]

theorem toFinOne_eq_C_of_eq_C (τ' : SeriesAlgHom k K' Unit) {x : K'} (h : τ' x = C x) : toFinOne τ' x = C x := by
  rw [toFinOne_apply, h, rename_C]

theorem toFinOne_eq_C_mul_one_add_X (τ' : SeriesAlgHom k K' Unit) {x : K'} (h : τ' x = C x * (1 + X ())) : toFinOne τ' x = C x * (1 + X 0) := by
  rw [toFinOne_apply, h, map_mul, map_add, map_one, rename_C, rename_X]
  rfl

theorem preservesCoeffs_toFinOne_iff (τ' : SeriesAlgHom k K' Unit) (R : Subalgebra k K') : PreservesCoeffs (toFinOne τ') R ↔ PreservesCoeffs τ' R := by
  unfold PreservesCoeffs
  simp only [toFinOne_apply, hasCoeffsIn_rename_iff]

theorem mapsToUnitMultiple_toFinOne_iff (τ' : SeriesAlgHom k K' Unit) (R : Subalgebra k K') (m : K') :
    MapsToUnitMultiple R (toFinOne τ') m ↔ MapsToUnitMultiple R τ' m := by
  constructor
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv u, (hasCoeffsIn_rename_iff _ _ _).2 hu, by rw [constantCoeff_rename_equiv, hu1], ?_⟩
    have := congrArg (rename (R := K') finOneEquiv) he
    rw [toFinOne_apply, map_mul, rename_C] at this
    rw [← this]
    exact (rename_symm_rename finOneEquiv.symm (τ' m)).symm
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv.symm u, (hasCoeffsIn_rename_iff _ _ _).2 hu, by rw [constantCoeff_rename_equiv, hu1], ?_⟩
    rw [toFinOne_apply, he, map_mul, rename_C]

end Desingularization.SemistableReduction.CubeTranslations.TorusLaw
