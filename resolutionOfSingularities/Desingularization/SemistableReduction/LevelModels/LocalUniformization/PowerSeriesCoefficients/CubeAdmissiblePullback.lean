import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem pullback_congr {W W' : ModelSpace vk K} {J J' : IdealSheaf vk K} (hW : W = W') (hJ : ∀ R ∈ W, J R = J' R)
    (R' : Subalgebra vk.integer K) : pullback W J R' = pullback W' J' R' := by
  subst hW
  unfold pullback
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, hJ R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (hJ R hR).symm ▸ hf⟩
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullbackIdeal_congr (i : K →ₐ[k] K') {V : ModelSpace vk K} {J J' : IdealSheaf vk K} (hJ : ∀ R ∈ V, J R = J' R)
    (R' : Subalgebra vk.integer K') : pullbackIdeal i V J R' = pullbackIdeal i V J' R' := by
  unfold pullbackIdeal
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, g, hg, rfl⟩
    exact ⟨R, hR, hd, g, hJ R hR ▸ hg, rfl⟩
  · rintro ⟨R, hR, hd, g, hg, rfl⟩
    exact ⟨R, hR, hd, g, (hJ R hR).symm ▸ hg, rfl⟩

theorem span_image_span_singleton (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR : R.map (i.restrictScalars vk.integer) ≤ R') (g : K) :
    span R' (i '' span R {g}) = span R' {i g} := by
  unfold span
  apply le_antisymm
  · rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hx)
    have ha : i (a : K) ∈ R' := hR ⟨a, a.2, rfl⟩
    refine Submodule.mem_span_singleton.2 ⟨⟨i a, ha⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, map_mul]
  · rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    rintro _ rfl
    exact ⟨g, Submodule.subset_span rfl, rfl⟩

theorem eq_of_isRestriction (i : K →ₐ[k] K') {u : GlobalPrincipalization.SeminormPoint vk K'} {w w' : GlobalPrincipalization.SeminormPoint vk K} (h : IsRestriction i u w)
    (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨hR, hv⟩ := h
  obtain ⟨hR', hv'⟩ := h'
  rcases w with ⟨R, vv, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', vv', _, _, _, _, _, _, _⟩
  simp only at hR hR' hv hv'
  subst hR
  subst hR'
  have : vv = vv' := funext fun f => (hv f).trans (hv' f).symm
  subst this
  rfl
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem isHomogeneous_of_isCube {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : (∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous A.F.G f → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous B.F.G (i f)) ∧ ∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  refine ⟨fun f ⟨l, hl⟩ => ⟨fun b => Sum.elim l 0 (σ b), by simpa using hσ l 0 f hl⟩,
    fun a => ⟨fun b => Sum.elim 0 (Pi.single a 1) (σ b), ?_⟩⟩
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have hp : (∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b) = v a := by
    rw [Fintype.prod_eq_single a (fun b hb => by simp [hb])]
    simp
  rwa [map_one, one_mul, hp] at h

theorem isAdmissibleIdeal_pullbackIdeal (hP : CubePullbackIdeals vk) (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) :
    B.F.IsAdmissibleIdeal B.variety (pullbackIdeal i A.variety s) := by
  obtain ⟨-, hJ⟩ := hP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hJ s hs.1
  have hX : B.variety = cubeModelSpace i A.F.X A.F.π v N := hc.X_eq
  refine ⟨hX ▸ h1, hX ▸ (h3 B.F.G (isHomogeneous_of_isCube hc).1 (isHomogeneous_of_isCube hc).2).2 hs.2.1, ?_⟩
  intro R' hR'
  have hc2 := h2 (pullback A.F.X A.F.π) hs.2.2 R' (hX ▸ hR')
  rw [hI.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR',
    pullbackIdeal_congr i (fun R hR => (hI.pull_self A.F.var A.F.idl hR).symm) R']
  exact hc2
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesGood
