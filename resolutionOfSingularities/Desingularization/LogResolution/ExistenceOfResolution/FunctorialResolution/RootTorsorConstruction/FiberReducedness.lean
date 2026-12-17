import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberProjection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.OffParameterZero
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberReducedness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.eq_zero_of_germ_rootParam_pow_mul_eq_zero (h1 : 1 ≤ r0) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme) (k : ℕ) (s : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z)
    (hs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ ⊤ z trivial ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0)) ^ k * s = 0) :
    s = 0 := by
  induction k generalizing s with
  | zero => simpa using hs
  | succ k ih =>
    apply ih
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.eq_zero_of_germ_rootParam_mul_eq_zero E r0 h1 z
    rw [← mul_assoc, ← pow_succ']
    exact hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isReduced_fiber_stalk_off_param_zero (h1 : 1 ≤ r0) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme)
    (hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι z ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    _root_.IsReduced ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_fiber_stalk_off_param_zero E r0 h1 z hz
  have := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z)
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isReduced_fiber_stalk (h1 : 1 ≤ r0) (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme) :
    _root_.IsReduced ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z) := by
  set τ : Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme, ⊤) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) with hτ
  refine ⟨fun s ⟨n, hn⟩ => ?_⟩
  obtain ⟨W, hzW, σ, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.exists_germ_eq s
  rw [← map_pow] at hn
  obtain ⟨W₁, hzW₁, i1, i2, h1'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ_eq z hzW hzW (σ ^ n) 0 (by rw [hn, map_zero])
  rw [map_zero] at h1'
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hzW₀, hW₀W₁⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.isBasis_affineOpens.exists_subset_of_mem_open hzW₁ W₁.2
  have hle : W₀ ≤ W₁ := hW₀W₁
  set σ₀ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.map (homOfLE (hle.trans i1.le)).op σ with hσ₀
  have hσn : σ₀ ^ n = 0 := by
    rw [hσ₀, ← map_pow, show (homOfLE (hle.trans i1.le)) = homOfLE hle ≫ i1 from Subsingleton.elim _ _, op_comp,
      Functor.map_comp, CommRingCat.comp_apply, h1', map_zero]
  set τ₀ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.map (homOfLE (le_top : W₀ ≤ ⊤)).op τ with hτ₀
  have hloc : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.map (homOfLE ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.basicOpen_le τ₀)).op σ₀ = 0 := by
    refine TopCat.Presheaf.section_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.sheaf _ _ 0 (fun x hx => ?_)
    have hx' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι x ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0} := by
      rw [Scheme.zeroLocus_singleton, Set.notMem_compl_iff]
      have : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.basicOpen τ := by
        rw [hτ₀, Scheme.basicOpen_res] at hx
        exact hx.2
      have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) =
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.basicOpen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subschemeι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0)) := Scheme.preimage_basicOpen _ _
      rw [← e] at this
      exact this
    have hred := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isReduced_fiber_stalk_off_param_zero E r0 h1 x hx'
    have hnil : IsNilpotent ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ _ x hx ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.map (homOfLE ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.basicOpen_le τ₀)).op σ₀)) :=
      ⟨n, by rw [← map_pow, ← map_pow, hσn, map_zero, map_zero]⟩
    exact (hred.eq_zero _ hnil).trans (map_zero _).symm
  have hL := hW₀.isLocalization_basicOpen τ₀
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers τ₀) _ σ₀).mp hloc
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.eq_zero_of_germ_rootParam_pow_mul_eq_zero E r0 h1 z k
  have := congrArg ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ W₀ z hzW₀) hk
  have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ W₀ z hzW₀ σ₀ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ W z hzW σ :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ W₀ z hzW₀ τ₀ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.germ ⊤ z trivial τ :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [map_mul, map_pow, map_zero, e1, e2] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_torsor_fiber_reduced : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberReduced.{u} p := fun E r0 h1 => by
  have : ∀ z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme, _root_.IsReduced ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.pulledBackIdeal p E r0).subscheme.presheaf.stalk z) :=
    fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isReduced_fiber_stalk E r0 h1 z
  exact isReduced_of_isReduced_stalk _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberReducedness
