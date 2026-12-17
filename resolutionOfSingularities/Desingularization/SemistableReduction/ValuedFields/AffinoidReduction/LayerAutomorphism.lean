import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ResidueFieldConjugation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LayerFactorization
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields

theorem exists_conjugate_automorphism {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : HullDynamics.universalExtension.{u}) : TowerLayerConjecture k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β _ _ _ _ _ _ E L _
  exact InvariantSubfields.residueFields_conj hU (Fact.out : p.Prime).ne_zero L

theorem exists_automorphism_of_field {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (hFG : HullDynamics.genericFiber.{u} k p) (hVol : HullDynamics.fiberVolume.{u} k p)
    (hVCF : HullDynamics.valuationCompatibleFiber.{u} k p) (hU : HullDynamics.universalExtension.{u}) (hSep : UniversalSplitting.SeparableIntermediate.{u} k p)
    (hFibExtInsep : UniversalSplitting.ExistsFibrationExtensionPurelyInseparable.{u} k p) (hTT : taylorTower.{u} p) : layerOfField k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S₀ κ w₀ β hv hFr hsj hP hJ hst E L hY
  obtain ⟨Y⟩ := hY
  have hEssFiniteType : Algebra.EssFiniteType k K := hFr.vff.1
  have ht : IsSeparatingBasis k t := hFr.sep
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨ε, tay, Φ, hopb, htc, hte, htle, hvc, htL, hfib, -⟩ :=
    level_residueField hTaylorExpansion hFG hVol hVCF hU hP ht L Y
  obtain ⟨tayj, S, hjc, hje, hjle, hgen, hSM, hΦeq, hSΦ, yM, hRM, hfibM⟩ :=
    level_maximalIdeal hTaylorExpansion hFG hVol hVCF hU hSep hP ht hEssFiniteType L
  obtain ⟨hcint, hct⟩ := taylor_constantCoeff L tay htc htle tayj hjc hje
  obtain ⟨tay', ht'c, ht'u, ht'le, ht'eq⟩ := taylor_expansion_residueField hTaylorExpansion L tay htc
  obtain ⟨w, hweq, htow, hw0, hwint⟩ := weight_of_tower hTT L tay (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.coeff L tay) (fun m => (hcint m).2) tayj hjc
    hct hgen (fun i => (hst.quot.1 i).1)
  have hKKj : ∀ h : S.M, L.η h ∈ L.KKj := fun h =>
    mem_invariantSubfield_of_level L ⟨h, by rw [← hSM]; exact h.2⟩
  have hΦc : ∀ h : S.M, Φ h = TowerLayerRing E.Q n (subst (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.coeff L tay) (S.Φ h)) := by
    intro h
    have e1 := htL h (mem_invariantSubfield L h)
    rw [← rescale_symm] at e1
    rw [hSΦ h (hKKj h), ← hct ⟨L.η h, hKKj h⟩ (mem_invariantSubfield L h), e1, AlgEquiv.apply_symm_apply]
  obtain ⟨c', hrad, hcc'⟩ := isRadical_C hFibExtInsep hVol E.big hEssFiniteType ht L.η Φ hvc hfib S yM hRM hfibM (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.coeff L tay)
    (fun m => (hcint m).2) hΦc
  obtain ⟨β', hfac⟩ := exists_factorization L hst.fac S hSM tayj hSΦ tay (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.coeff L tay) (fun m => (hcint m).2) hct
    tay' ht'le ht'eq w hweq hw0 hwint c' hrad hcc'
  exact ⟨TowerLayer.mk Y.iso Y.closed (mem_invariantSubfield L) ε hopb tay htc hte htle Φ hvc
    (fun h => htL h (mem_invariantSubfield L h))
    (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (fun i => rfl)
    S hSM hΦeq tayj hjc hje hjle (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.coeff L tay) hcint hct w β' hfac hweq tay' ht'c ht'u ht'le ht'eq
    ⟨c', hrad, hcc'⟩ htow⟩

theorem exists_automorphism_of_level {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hK : ExistsLayerOverField k p) (hOfK : layerOfField k p) : ExistsTowerLayer k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β h1 h2 h3 h4 h5 h6 E L
  exact hOfK K P v ι n t s j hj S κ w β h1 h2 h3 h4 h5 h6 E L
    (hK K P v ι n t s j hj S κ w β h1 h2 h3 h4 h5 h6 E L)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
