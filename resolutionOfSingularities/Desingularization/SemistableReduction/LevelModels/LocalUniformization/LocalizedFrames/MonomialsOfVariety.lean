import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {H a b c : IdealSheaf vk A.K} {M e : ℕ} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : SeminormPoint vk K'} {w w' : SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  cases w; cases w'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  have e1 := h1.trans h1'.symm
  have e2 : _ = _ := funext fun f => (h2 f).trans (h2' f).symm
  subst e1; subst e2; rfl

theorem idealNorm_pullbackIdeal (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {u : B.Point} (hu : u ∈ B.F.tube B.variety) {w : A.Point}
    (hw : IsRestriction i u w) {J : IdealSheaf vk A.K} (hJ : IsCoherentIdealSheaf A.variety J) : B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J w := by
  obtain ⟨w₀, -, h0, -, hn, -⟩ := (Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction h0 hw] at hn
  exact hn J hJ

theorem monomials_subset_of_dominates (L : AlgebraicLemmas vk) {z S R'' : Subalgebra vk.integer B.K} (h'' : R'' ∈ B.variety) (hlz : CommutativeAlgebra.IsLocalSubalgebra z) (hlS : CommutativeAlgebra.IsLocalSubalgebra S)
    (dz : Dominates z R'') (dS : Dominates S z) : monomials B.boundaryIdeal z ⊆ monomials B.boundaryIdeal S := by
  apply Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.monomials_subset_of_le dS.1
  show pullback B.F.X B.F.π S = span S (pullback B.F.X B.F.π z)
  rw [L.idls.pull_at B.F.var h'' hlS (dominates_trans dS dz), L.idls.pull_at B.F.var h'' hlz dz]
  unfold span
  rw [span_span_of_le dS.1]

theorem mem_monomials_of_mem_variety (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hc : IsCubeInOneVariable A B i T N) {R'' : Subalgebra vk.integer B.K} (h'' : R'' ∈ B.variety) :
    T ∈ monomials B.boundaryIdeal R'' := by
  have h := ((Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.1 ()).2 R'' h''
  rw [monomials_congr (L.idls.pull_self B.F.var B.F.idl h'')]
  exact h

theorem idealNorm_eq_of_hasCenter_of_isPrincipalAt (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁)
    {z S : Subalgebra vk.integer B.K} (hcnz : z ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M)) (hZS : monomials B.boundaryIdeal z ⊆ monomials B.boundaryIdeal S)
    {u η : B.Point} (hu : u ∈ B.F.tube B.variety) (hη : η ∈ B.F.tube B.variety) (hcu : u.HasCenter z) (hcη : η.HasCenter z)
    (hm : ∀ m ∈ monomials B.boundaryIdeal S, η.v m = u.v m) {w w' : A.Point} (hw : IsRestriction i u w) (hw' : IsRestriction i η w')
    {J : IdealSheaf vk A.K} (hJ : A.IsStableIdeal J) (hp : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety J)) z) : A.idealNorm J w' = A.idealNorm J w := by
  have hq : B.F.IsAdmissibleIdeal B.variety (wallBlowupIdeal A B i T s a b c M) := hR.set.loc.st.1
  obtain ⟨m, hmM, -, hv⟩ := Cc.cn.pr_mono hq (isStableIdeal_pullbackIdeal Fm hR.set.cube hJ).1 hcnz hp
  rw [← idealNorm_pullbackIdeal Fm hR.set.cube hu hw hJ.1.1, ← idealNorm_pullbackIdeal Fm hR.set.cube hη hw' hJ.1.1]
  show idealNorm B.variety (pullbackIdeal i A.variety J) η = idealNorm B.variety (pullbackIdeal i A.variety J) u
  rw [hv η ⟨hη.1, hη.2.1, z, rfl, hcη⟩, hv u ⟨hu.1, hu.2.1, z, rfl, hcu⟩]
  exact hm m (hZS hmM)

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
