import Desingularization.SemistableReduction.LocalDominatingModels.RestrictPoint
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.StableQIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.compactSpace_locusPoint (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : CompactSpace (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact isCompact_iff_compactSpace.mp (L.tubeTopology.lcompact A.K A.j A.F).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hausdorffSpace_locusPoint (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : T2Space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  let ι := {J : Desingularization.LogRegularModels.IdealSheaf k A.K // Desingularization.LogRegularModels.IsCoherentIdeal A.F.X J ∧ Desingularization.LogRegularModels.IsCosupportedIn A.F.X J A.F.π}
  refine T2Space.of_injective_continuous (f := fun (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint A) (J : ι) => Desingularization.LogRegularModels.idealNorm A.space J.1 u.1) ?_
    (continuous_pi fun J => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_idealNorm J.1 J.2)
  intro u u' h
  have e : ∀ J : ι, Desingularization.LogRegularModels.idealNorm A.space J.1 u.1 = Desingularization.LogRegularModels.idealNorm A.space J.1 u'.1 := fun J => congrFun h J
  have hi : Inseparable u.1 u'.1 := by
    unfold Inseparable
    simp only [Desingularization.LogRegularModels.TorusInvariantPair.normTopology, nhds_iInf, nhds_induced, e]
  exact Subtype.ext ((L.tubeTopology.lcompact A.K A.j A.F).2.1 u.1 u.2 u'.1 u'.2 hi)

variable (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k)
include Fm

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.exists_isRestriction {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) :
    ∃ w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S), IsRestriction (Y.i h) u.1 w.1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, -⟩ := hres u.1 u.2.1
  exact ⟨⟨w, hw, hπ.symm.trans u.2.2⟩, hr⟩

noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S) :=
  (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.exists_isRestriction Fm Y h u).choose

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) : IsRestriction (Y.i h) u.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h u).1 :=
  (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.exists_isRestriction Fm Y h u).choose_spec

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_eq_of_isRestriction {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) {w : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S)} (hw : IsRestriction (Y.i h) u.1 w.1) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h u = w :=
  Subtype.ext (eq_of_isRestriction (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y h u) hw)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_self {S : Finset Desingularization.Patching.Variable} (h : S ⊆ S) (z : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A S)) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h z = z := by
  refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_eq_of_isRestriction Fm Y h z ⟨?_, fun f => by rw [Y.i_refl]⟩
  ext f; rw [Subalgebra.mem_comap, Y.i_refl]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_restrictPoint {R S T : Finset Desingularization.Patching.Variable} (h : R ⊆ S) (h' : S ⊆ T) (z : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h' z) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y (h.trans h') z := by
  have a := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y h' z
  have b := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y h (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h' z)
  refine (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint_eq_of_isRestriction Fm Y (h.trans h') z ⟨?_, fun f => ?_⟩).symm
  · rw [b.1, a.1]; ext f; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, Subalgebra.mem_comap, Y.i_i]
  · rw [b.2, a.2, Y.i_i]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pullAlong_eq_restrictPoint {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (J : Desingularization.LogRegularModels.IdealSheaf k (Y.A S).K) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal (Y.A S).space J)
    (u : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.LocusPoint (Y.A T)) : (Y.A T).idealNorm (pullAlong (Y.i h) (Y.A S).space J) u.1 = (Y.A S).idealNorm J (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h u).1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, hn, -⟩ := hres u.1 u.2.1
  rw [hn J hJ, eq_of_isRestriction hr (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isRestriction_restrictPoint Fm Y h u)]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_restrictPoint {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) : Continuous (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.restrictPoint Fm Y h) := by
  obtain ⟨-, -, -, -, hidl, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  apply continuous_induced_rng.2
  apply continuous_iInf_rng.2
  intro J
  apply continuous_induced_rng.2
  have := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.continuous_idealNorm _ (hidl J.1 J.2.1 J.2.2)
  convert this using 1
  funext u
  exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pullAlong_eq_restrictPoint Fm Y h J.1 J.2.1 u).symm

end Desingularization.SemistableReduction.Cubes.LogNorm
