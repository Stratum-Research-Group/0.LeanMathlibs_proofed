import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.DominanceLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A : LocalizedFrame vk}

theorem compactSpace_normalizedTubeSpace (L : AlgebraicLemmas vk) : CompactSpace (NormalizedTubeSpace A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact isCompact_iff_compactSpace.mp (L.tubeTopology.lcompact A.K A.j A.F).1

theorem normalizedTubeSpace_isHausdorff (L : AlgebraicLemmas vk) : T2Space (NormalizedTubeSpace A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  let ι := {J : IdealSheaf vk A.K // IsCoherentIdealSheaf A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}
  refine T2Space.of_injective_continuous (f := fun (u : NormalizedTubeSpace A) (J : ι) => idealNorm A.variety J.1 u.1) ?_
    (continuous_pi fun J => continuous_idealNorm J.1 J.2)
  intro u u' h
  have e : ∀ J : ι, idealNorm A.variety J.1 u.1 = idealNorm A.variety J.1 u'.1 := fun J => congrFun h J
  have hi : Inseparable u.1 u'.1 := by
    unfold Inseparable
    simp only [EquivariantVarietyWithBoundary.normTopology, nhds_iInf, nhds_induced, e]
  exact Subtype.ext ((L.tubeTopology.lcompact A.K A.j A.F).2.1 u.1 u.2 u'.1 u'.2 hi)

theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : GlobalPrincipalization.SeminormPoint vk K} (hR : w.R = w'.R)
    (hv : ∀ f, w.v f = w'.v f) : w = w' := by
  cases w; cases w'
  cases hR
  have := funext hv
  subst this
  rfl

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPrincipalization.SeminormPoint vk K'} {w w' : GlobalPrincipalization.SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) fun f => (h.2 f).trans (h'.2 f).symm

variable (Fm : CubeFamilyProperties vk) (Y : CubeSystem vk)
include Fm

theorem exists_isRestriction {S T : Finset VariableIndex} (h : S ⊆ T) (u : NormalizedTubeSpace (Y.A T)) :
    ∃ w : NormalizedTubeSpace (Y.A S), IsRestriction (Y.i h) u.1 w.1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cube_properties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, -⟩ := hres u.1 u.2.1
  exact ⟨⟨w, hw, hπ.symm.trans u.2.2⟩, hr⟩

noncomputable def restrictPoint {S T : Finset VariableIndex} (h : S ⊆ T) (u : NormalizedTubeSpace (Y.A T)) : NormalizedTubeSpace (Y.A S) :=
  (exists_isRestriction Fm Y h u).choose

theorem isRestriction_restrictPoint {S T : Finset VariableIndex} (h : S ⊆ T) (u : NormalizedTubeSpace (Y.A T)) : IsRestriction (Y.i h) u.1 (restrictPoint Fm Y h u).1 :=
  (exists_isRestriction Fm Y h u).choose_spec

theorem restrictPoint_eq_of_isRestriction {S T : Finset VariableIndex} (h : S ⊆ T) (u : NormalizedTubeSpace (Y.A T)) {w : NormalizedTubeSpace (Y.A S)} (hw : IsRestriction (Y.i h) u.1 w.1) :
    restrictPoint Fm Y h u = w :=
  Subtype.ext (isRestriction_unique (isRestriction_restrictPoint Fm Y h u) hw)

theorem restrictPoint_self {S : Finset VariableIndex} (h : S ⊆ S) (z : NormalizedTubeSpace (Y.A S)) : restrictPoint Fm Y h z = z := by
  refine restrictPoint_eq_of_isRestriction Fm Y h z ⟨?_, fun f => by rw [Y.i_refl]⟩
  ext f; rw [Subalgebra.mem_comap, AlgHom.restrictScalars_apply, Y.i_refl]

theorem restrictPoint_restrictPoint {R S T : Finset VariableIndex} (h : R ⊆ S) (h' : S ⊆ T) (z : NormalizedTubeSpace (Y.A T)) :
    restrictPoint Fm Y h (restrictPoint Fm Y h' z) = restrictPoint Fm Y (h.trans h') z := by
  have a := isRestriction_restrictPoint Fm Y h' z
  have b := isRestriction_restrictPoint Fm Y h (restrictPoint Fm Y h' z)
  refine (restrictPoint_eq_of_isRestriction Fm Y (h.trans h') z ⟨?_, fun f => ?_⟩).symm
  · rw [b.1, a.1]; ext f; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, Subalgebra.mem_comap]
    simp only [AlgHom.restrictScalars_apply]; rw [Y.i_i]
  · rw [b.2, a.2, Y.i_i]

theorem idealNorm_pullbackIdeal_eq_restrictPoint {S T : Finset VariableIndex} (h : S ⊆ T) (J : IdealSheaf vk (Y.A S).K) (hJ : IsCoherentIdealSheaf (Y.A S).variety J)
    (u : NormalizedTubeSpace (Y.A T)) : (Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).variety J) u.1 = (Y.A S).idealNorm J (restrictPoint Fm Y h u).1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cube_properties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, hn, -⟩ := hres u.1 u.2.1
  rw [hn J hJ, isRestriction_unique hr (isRestriction_restrictPoint Fm Y h u)]

theorem continuous_restrictPoint {S T : Finset VariableIndex} (h : S ⊆ T) : Continuous (restrictPoint Fm Y h) := by
  obtain ⟨-, -, -, -, hidl, -⟩ := Fm.cube_properties _ _ _ _ _ _ (Y.cube h)
  apply continuous_induced_rng.2
  apply continuous_iInf_rng.2
  intro J
  apply continuous_induced_rng.2
  have := continuous_idealNorm _ (hidl J.1 J.2.1 J.2.2)
  convert this using 1
  funext u
  exact (idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h J.1 J.2.1 u).symm

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
