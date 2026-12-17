import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BaseFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarIdealMonomial
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra k K'} (h : Dominates R S) (h' : Dominates S T) : Dominates R T :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem dominates_comap_of_dominates_map {R' : Subalgebra k K'} {R₁ : Subalgebra k K} (h : Dominates R' (R₁.map i)) :
    Dominates (R'.comap i) R₁ := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x hx => ⟨h.1 ⟨x, hx.1, rfl⟩, fun hu => ?_⟩⟩
  have hn : i x ∈ nonUnitsIn (R₁.map i) := by
    refine ⟨⟨x, hx.1, rfl⟩, fun hu' => hx.2 ⟨hx.1, hu.2.1, ?_⟩⟩
    obtain ⟨y, hy, e⟩ := hu'.2.2
    rw [← map_inv₀] at e
    rw [← i.toRingHom.injective e]
    exact hy
  refine (h.2 hn).2 ⟨hu.1, fun h0 => hu.2.1 (i.toRingHom.injective (by rw [map_zero]; exact h0)), ?_⟩
  rw [← map_inv₀]
  exact hu.2.2

theorem isLocalSubalgebra_comap {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra R') : BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, fun h0 => h1.2.1 (by rw [h0, map_zero]), ?_⟩
    show i x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h1.2.2
  · right
    have e : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    refine ⟨show i (1 - x) ∈ R' by rw [e]; exact h1.1,
      fun h0 => h1.2.1 (by rw [← e, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ R'
    rw [map_inv₀, e]
    exact h1.2.2

theorem principalIdeal_pow (T : K') (M : ℕ) : (principalIdeal (T ^ M) : IdealSheaf k K') = powIdeal (principalIdeal T) M := by
  funext R
  unfold principalIdeal powIdeal spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem pullbackIdeal_eq_spanIn_image (hVar : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K} (h0 : R₀ ∈ X)
    {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (hd : Dominates R' (R₀.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J R' = spanIn R' (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, d, f, hf, rfl⟩
    have := hVar.dom_eq hX hR h0 (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i d) (dominates_comap_of_dominates_map i hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h0, hd, f, hf, rfl⟩

theorem isLocalSubalgebra_of_isNormalSeparatedVariety (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) {Y : BirationalSpace k K'} (hY : IsNormalSeparatedVariety Y) {R : Subalgebra k K'}
    (h : R ∈ Y) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVar.pt hY h
  exact (hB.spec_iff.1 hRA).1

theorem pullback_pullbackIdeal_eq (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} {Y : BirationalSpace k K'}
    (hX : IsNormalSeparatedVariety X) (hY : IsNormalSeparatedVariety Y) {R₀ : Subalgebra k K} {R'' R' : Subalgebra k K'} (h0 : R₀ ∈ X)
    (h'' : R'' ∈ Y) (d'' : Dominates R'' (R₀.map i)) (hl : BirationalSubalgebras.IsLocalSubalgebra R') (hd : Dominates R' R'') (J : IdealSheaf k K) :
    pullback Y (pullbackIdeal i X J) R' = pullbackIdeal i X J R' := by
  rw [hI.pull_at hY h'' hl hd, pullbackIdeal_eq_spanIn_image i hVar hX h0 (isLocalSubalgebra_of_isNormalSeparatedVariety hB hVar hY h'') d'' J,
    pullbackIdeal_eq_spanIn_image i hVar hX h0 hl (dominates_trans hd d'') J]
  unfold spanIn
  rw [span_span_of_le hd.1]

end

section
variable [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isCubeOneVariable (hc : IsCubeOneVariable A B i T N) {R'' : Subalgebra k B.K} (h : R'' ∈ B.space) :
    ∃ R₀ ∈ A.space, Dominates R'' (R₀.map i) := by
  have h' := h
  change R'' ∈ B.F.X at h'
  rw [hc.X_eq] at h'
  obtain ⟨R₀, h0, d, -⟩ := h'
  exact ⟨R₀, h0, d⟩

theorem pullback_pullbackIdeal_eq_of_isCubeOneVariable (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i T N) {R' : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Dominates R' R'') (J : IdealSheaf k A.K) : pullback B.space (pullbackIdeal i A.space J) R' = pullbackIdeal i A.space J R' := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_isCubeOneVariable hc h''
  exact pullback_pullbackIdeal_eq i L.base L.idls L.var A.F.var B.F.var h0 h'' d'' hl d J

theorem exists_pullbackIdeal_eq_spanIn_image_of_isCubeOneVariable (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i T N) {R' : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Dominates R' R'') : ∃ R₀ ∈ A.space, Dominates R' (R₀.map i) ∧
      ∀ J : IdealSheaf k A.K, pullbackIdeal i A.space J R' = spanIn R' (i '' J R₀) := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_isCubeOneVariable hc h''
  exact ⟨R₀, h0, dominates_trans d d'', fun J => pullbackIdeal_eq_spanIn_image i L.var A.F.var h0 hl (dominates_trans d d'') J⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
