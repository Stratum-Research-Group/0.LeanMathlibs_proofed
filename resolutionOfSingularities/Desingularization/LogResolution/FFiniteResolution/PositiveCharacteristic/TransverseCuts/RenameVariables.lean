import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.GaussExtensionCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ τ : Type}

noncomputable def renameVars (e : σ ≃ τ) (B : PowerSeriesHom k K σ) : PowerSeriesHom k K τ :=
  ((renameEquiv K e).toAlgHom.restrictScalars (⊥ : Subfield k)).comp B

theorem renameVars_apply (e : σ ≃ τ) (B : PowerSeriesHom k K σ) (f : K) : renameVars e B f = rename e (B f) := by
  have _h : rescaleFamily (fun _ : σ => (0 : K)) B = rescaleFamily (fun _ : σ => (0 : K)) B := by
    simp only [rescaleFamily]
  rfl

theorem coeff_rename_equiv (e : σ ≃ τ) (F : MvPowerSeries σ K) (d : τ →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext i
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
      ← Finsupp.mapDomain_comp]
    simp only [Function.comp_def, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    exact (DFunLike.congr_fun (Finsupp.mapDomain_id (v := d)) i).symm
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename (R := K) e.toEmbedding F _

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.VariableRenaming
