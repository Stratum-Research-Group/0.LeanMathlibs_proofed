import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTubeGoodOfGood
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_congr {W W' : BirationalSpace k K} {J J' : IdealSheaf k K} (hW : W = W') (hJ : ∀ R ∈ W, J R = J' R)
    (R' : Subalgebra k K) : pullback W J R' = pullback W' J' R' := by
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
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullbackIdeal_congr (i : K →ₐ[k] K') {V : BirationalSpace k K} {J J' : IdealSheaf k K} (hJ : ∀ R ∈ V, J R = J' R)
    (R' : Subalgebra k K') : pullbackIdeal i V J R' = pullbackIdeal i V J' R' := by
  unfold pullbackIdeal
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hd, g, hg, rfl⟩
    exact ⟨R, hR, hd, g, hJ R hR ▸ hg, rfl⟩
  · rintro ⟨R, hR, hd, g, hg, rfl⟩
    exact ⟨R, hR, hd, g, (hJ R hR).symm ▸ hg, rfl⟩

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R') (g : K) :
    spanIn R' (i '' spanIn R {g}) = spanIn R' {i g} := by
  unfold spanIn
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

theorem eq_of_isRestriction (i : K →ₐ[k] K') {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w)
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
variable {k : Type u} [Field k]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem isHomogeneous_map_and_vars_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A.F.G f → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G (i f)) ∧ ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G (v a) := by
  classical
  obtain ⟨σ, hσ⟩ := hc.wt
  refine ⟨fun f ⟨l, hl⟩ => ⟨fun b => Sum.elim l 0 (σ b), by simpa using hσ l 0 f hl⟩,
    fun a => ⟨fun b => Sum.elim 0 (Pi.single a 1) (σ b), ?_⟩⟩
  have h := hσ 0 (Pi.single a 1) 1 A.F.G.one
  have hp : (∏ b, v b ^ (Pi.single a (1 : ℤ) : ι → ℤ) b) = v a := by
    rw [Fintype.prod_eq_single a (fun b hb => by simp [hb])]
    simp
  rwa [map_one, one_mul, hp] at h

theorem isAdmissibleIdeal_pullbackIdeal (hP : CubePullbackIdeals k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) :
    B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space s) := by
  obtain ⟨-, hJ⟩ := hP i ι v N A.F (isCubeVariables_of_isCube hc) A.pp
  obtain ⟨h1, h2, h3⟩ := hJ s hs.1
  have hX : B.space = monomialCube i A.F.X A.F.π v N := hc.X_eq
  refine ⟨hX ▸ h1, hX ▸ (h3 B.F.G (isHomogeneous_map_and_vars_of_isCube hc).1 (isHomogeneous_map_and_vars_of_isCube hc).2).2 hs.2.1, ?_⟩
  intro R' hR'
  have hc2 := h2 (pullback A.F.X A.F.π) hs.2.2 R' (hX ▸ hR')
  rw [hI.pull_self B.F.var B.F.idl hR', hc.π_eq R' hR',
    pullbackIdeal_congr i (fun R hR => (hI.pull_self A.F.var A.F.idl hR).symm) R']
  exact hc2
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTubeGoodOfGood
