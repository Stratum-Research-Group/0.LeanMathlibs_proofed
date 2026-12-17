import Desingularization.SemistableReduction.LocalDominatingModels.CubeLifts
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CubeExtensionSpace
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.IsCubeOfComp
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] {K₁ K₂ K₃ : Type u} [Field K₁] [Algebra k K₁] [Field K₂] [Algebra k K₂]
  [Field K₃] [Algebra k K₃] {ι κ ι' : Type} {e : ι ⊕ κ ≃ ι'}

end

section
variable {k : Type u} [Field k] {A B C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {h : B.K →ₐ[k] C.K}
  {ι κ ι' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] {e : ι ⊕ κ ≃ ι'} {v : ι → B.K} {v' : ι' → C.K}
  {N' : ι' → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.lifts_of_isCube_comp (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hb : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a))))
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N') (hv : ∀ a, h (v a) = v' (e (Sum.inl a))) :
    LiftsChain h (fun b => v' (e (Sum.inr b))) B.c.M C.c.M := by
  have hB := L.base
  have hV := L.var
  unfold LiftsChain
  refine forall₂_of_forall₂_of_forall₂ (fun mA mB mC P Q => ?_) hb.lifts hc.lifts
  intro R'' hR''
  obtain ⟨R, hR, R', hR'B, hd', hd'', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp.exists_dominates_mem_spec_cubeChart L hb hc hv hR''
  have hloc := NormalizedBlowupProperties.isLocalSubalgebra_of_mem_variety hB hV C.F.var hR''
  have hSR' : Desingularization.LogRegularModels.Dominates (R''.comap h) R' := dominates_comap_of_dominates_map h hd''
  have hSloc : BirationalAlgebra.IsLocalSubalgebra (R''.comap h) := isLocalSubalgebra_comap h hloc
  have hcc : R''.comap (h.comp i) = (R''.comap h).comap i := by ext x; exact Iff.rfl
  have hT : Desingularization.LogRegularModels.Dominates (R''.comap (h.comp i)) (R'.comap i) := by rw [hcc]; exact dominates_comap_comap i hSR'
  have hTR : Desingularization.LogRegularModels.Dominates (R'.comap i) R := dominates_comap_of_dominates_map i hd'
  have hTloc : BirationalAlgebra.IsLocalSubalgebra (R''.comap (h.comp i)) := isLocalSubalgebra_comap _ hloc
  obtain ⟨PB1, PB2⟩ := P R' hR'B
  obtain ⟨QC1, QC2⟩ := Q R'' hR''
  constructor
  · intro p'' hp''
    obtain ⟨p, hp, hI2⟩ := QC1 p'' hp''
    have hp1 : p ∈ mA.presentationsAt R := at_subset_at_of_dominates_of_isLocalSubalgebra hV A.F.var mA hR hTloc (dominates_trans hT hTR) hp
    obtain ⟨p', hp', hI1⟩ := PB2 p (at_subset_at_of_dominates mA hTR hp1)
    exact ⟨p', at_subset_at_of_dominates mB hSR' hp', ind_of_comp hv hb.gen hI1 hI2⟩
  · intro p' hp'
    have hp'1 : p' ∈ mB.presentationsAt R' := at_subset_at_of_dominates_of_isLocalSubalgebra hV B.F.var mB hR'B hSloc hSR' hp'
    obtain ⟨p, hp, hI1⟩ := PB1 p' hp'1
    obtain ⟨p'', hp'', hI2⟩ := QC2 p (at_subset_at_of_dominates mA hT hp)
    exact ⟨p'', hp'', ind_of_comp hv hb.gen hI1 hI2⟩
end
end Desingularization.SemistableReduction.Cubes.IsCubeOfComp
