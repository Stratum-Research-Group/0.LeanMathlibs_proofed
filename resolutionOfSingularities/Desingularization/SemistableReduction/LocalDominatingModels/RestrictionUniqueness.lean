import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.RoundIdealModelCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M e : ℕ} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w w' : Desingularization.LogRegularModels.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  cases w; cases w'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  have e1 := h1.trans h1'.symm
  have e2 : _ = _ := funext fun f => (h2 f).trans (h2' f).symm
  subst e1; subst e2; rfl

theorem idealNorm_pullAlong (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {w : A.Point}
    (hw : IsRestriction i u w) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) : B.idealNorm (pullAlong i A.space J) u = A.idealNorm J w := by
  obtain ⟨w₀, -, h0, -, hn, -⟩ := (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.2.1 u hu
  rw [isRestriction_unique h0 hw] at hn; exact hn J hJ

theorem monomials_subset_of_dominates (L : LocalAlgebraInputs k) {z S R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space) (hlz : BirationalAlgebra.IsLocalSubalgebra z) (hlS : BirationalAlgebra.IsLocalSubalgebra S)
    (dz : Desingularization.LogRegularModels.Dominates z R'') (dS : Desingularization.LogRegularModels.Dominates S z) : Desingularization.LogRegularModels.monomials B.uniformizerIdeal z ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal S := by
  apply Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mono_subset_of_le dS.1
  show Desingularization.LogRegularModels.pullback B.F.X B.F.π S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback B.F.X B.F.π z)
  rw [L.idls.pull_at B.F.var h'' hlS (dominates_trans dS dz), L.idls.pull_at B.F.var h'' hlz dz]
  unfold Desingularization.LogRegularModels.spanIn; rw [span_coe_span_of_le dS.1]

theorem mem_monomials_of_mem_space (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (hc : IsOneVariableCube A B i T N) {R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space) :
    T ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal R'' := by
  have h := ((Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.1 ()).2 R'' h''
  rw [monomials_congr (L.idls.pull_self B.F.var B.F.idl h'')]; exact h

theorem idealNorm_eq_of_hasCenter_eq (Fm : CubeTorusBallProperties k) (Cc : NormCalculus k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁)
    {z S : Subalgebra k B.K} (hcnz : z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (roundIdeal A B i T s a b c M)) (hZS : Desingularization.LogRegularModels.monomials B.uniformizerIdeal z ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal S)
    {u η : B.Point} (hu : u ∈ B.F.tube B.space) (hη : η ∈ B.F.tube B.space) (hcu : u.HasCenter z) (hcη : η.HasCenter z)
    (hm : ∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal S, η.v m = u.v m) {w w' : A.Point} (hw : IsRestriction i u w) (hw' : IsRestriction i η w')
    {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.IsStable J) (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J)) z) : A.idealNorm J w' = A.idealNorm J w := by
  have hq : B.F.IsAdmissibleIdeal B.space (roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  obtain ⟨m, hmM, -, hv⟩ := Cc.cn.pr_mono hq (isStable_pullAlong Fm hR.set.cube hJ).1 hcnz hp
  rw [← idealNorm_pullAlong Fm hR.set.cube hu hw hJ.1.1, ← idealNorm_pullAlong Fm hR.set.cube hη hw' hJ.1.1]
  show Desingularization.LogRegularModels.idealNorm B.space (pullAlong i A.space J) η = Desingularization.LogRegularModels.idealNorm B.space (pullAlong i A.space J) u
  rw [hv η ⟨hη.1, hη.2.1, z, rfl, hcη⟩, hv u ⟨hu.1, hu.2.1, z, rfl, hcu⟩]
  exact hm m (hZS hmM)

end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
