import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DominatedLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A : LocalizedFrame k}

theorem compactSpace_normalizedTube (L : CommutativeAlgebraHypotheses k) : CompactSpace (NormalizedTube A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact isCompact_iff_compactSpace.mp (L.tubeTopology.lcompact A.K A.j A.F).1

theorem hausdorffSpace_normalizedTube (L : CommutativeAlgebraHypotheses k) : T2Space (NormalizedTube A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  let ι := {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}
  refine T2Space.of_injective_continuous (f := fun (u : NormalizedTube A) (J : ι) => idealNorm A.space J.1 u.1) ?_
    (continuous_pi fun J => continuous_idealNorm J.1 J.2)
  intro u u' h
  have e : ∀ J : ι, idealNorm A.space J.1 u.1 = idealNorm A.space J.1 u'.1 := fun J => congrFun h J
  have hi : Inseparable u.1 u'.1 := by
    unfold Inseparable
    simp only [TorusVarietyWithBoundary.normTopology, nhds_iInf, nhds_induced, e]
  exact Subtype.ext ((L.tubeTopology.lcompact A.K A.j A.F).2.1 u.1 u.2 u'.1 u'.2 hi)

theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : GlobalPresentations.SeminormPoint k K} (hR : w.R = w'.R)
    (hv : ∀ f, w.v f = w'.v f) : w = w' := by
  cases w; cases w'
  cases hR
  have := funext hv
  subst this
  rfl

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) fun f => (h.2 f).trans (h'.2 f).symm

variable (Fm : FamilyProperties k) (Y : CubeSystem k)
include Fm

theorem exists_isRestriction {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) :
    ∃ w : NormalizedTube (Y.A S), IsRestriction (Y.i h) u.1 w.1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, -⟩ := hres u.1 u.2.1
  exact ⟨⟨w, hw, hπ.symm.trans u.2.2⟩, hr⟩

noncomputable def restrictPoint {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) : NormalizedTube (Y.A S) :=
  (exists_isRestriction Fm Y h u).choose

theorem isRestriction_restrictPoint {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) : IsRestriction (Y.i h) u.1 (restrictPoint Fm Y h u).1 :=
  (exists_isRestriction Fm Y h u).choose_spec

theorem restrictPoint_eq_of_isRestriction {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) {w : NormalizedTube (Y.A S)} (hw : IsRestriction (Y.i h) u.1 w.1) :
    restrictPoint Fm Y h u = w :=
  Subtype.ext (isRestriction_unique (isRestriction_restrictPoint Fm Y h u) hw)

theorem restrictPoint_refl {S : Finset Variable} (h : S ⊆ S) (z : NormalizedTube (Y.A S)) : restrictPoint Fm Y h z = z := by
  refine restrictPoint_eq_of_isRestriction Fm Y h z ⟨?_, fun f => by rw [Y.i_refl]⟩
  ext f; rw [Subalgebra.mem_comap, Y.i_refl]

theorem restrictPoint_restrictPoint {R S T : Finset Variable} (h : R ⊆ S) (h' : S ⊆ T) (z : NormalizedTube (Y.A T)) :
    restrictPoint Fm Y h (restrictPoint Fm Y h' z) = restrictPoint Fm Y (h.trans h') z := by
  have a := isRestriction_restrictPoint Fm Y h' z
  have b := isRestriction_restrictPoint Fm Y h (restrictPoint Fm Y h' z)
  refine (restrictPoint_eq_of_isRestriction Fm Y (h.trans h') z ⟨?_, fun f => ?_⟩).symm
  · rw [b.1, a.1]; ext f; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, Subalgebra.mem_comap, Y.i_i]
  · rw [b.2, a.2, Y.i_i]

theorem idealNorm_pullbackIdeal_eq_restrictPoint {S T : Finset Variable} (h : S ⊆ T) (J : IdealSheaf k (Y.A S).K) (hJ : IsCoherentIdeal (Y.A S).space J)
    (u : NormalizedTube (Y.A T)) : (Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).space J) u.1 = (Y.A S).idealNorm J (restrictPoint Fm Y h u).1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, hn, -⟩ := hres u.1 u.2.1
  rw [hn J hJ, isRestriction_unique hr (isRestriction_restrictPoint Fm Y h u)]

theorem continuous_restrictPoint {S T : Finset Variable} (h : S ⊆ T) : Continuous (restrictPoint Fm Y h) := by
  obtain ⟨-, -, -, -, hidl, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  apply continuous_induced_rng.2
  apply continuous_iInf_rng.2
  intro J
  apply continuous_induced_rng.2
  have := continuous_idealNorm _ (hidl J.1 J.2.1 J.2.2)
  convert this using 1
  funext u
  exact (idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h J.1 J.2.1 u).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
