import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.FrameWithChain
import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealMonomial
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra k K'} (h : Desingularization.LogRegularModels.Dominates R S) (h' : Desingularization.LogRegularModels.Dominates S T) : Desingularization.LogRegularModels.Dominates R T :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem dominates_comap_of_dominates_map {R' : Subalgebra k K'} {R₁ : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' (R₁.map i)) :
    Desingularization.LogRegularModels.Dominates (R'.comap i) R₁ := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x hx => ⟨h.1 ⟨x, hx.1, rfl⟩, fun hu => ?_⟩⟩
  have hn : i x ∈ Desingularization.LogRegularModels.nonUnits (R₁.map i) := by
    refine ⟨⟨x, hx.1, rfl⟩, fun hu' => hx.2 ⟨hx.1, hu.2.1, ?_⟩⟩
    obtain ⟨y, hy, e⟩ := hu'.2.2
    rw [← map_inv₀] at e
    rw [← i.toRingHom.injective e]; exact hy
  refine (h.2 hn).2 ⟨hu.1, fun h0 => hu.2.1 (i.toRingHom.injective (by rw [map_zero]; exact h0)), ?_⟩
  rw [← map_inv₀]; exact hu.2.2

theorem isLocalSubalgebra_comap {R' : Subalgebra k K'} (h : BirationalAlgebra.IsLocalSubalgebra R') : BirationalAlgebra.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, fun h0 => h1.2.1 (by rw [h0, map_zero]), ?_⟩
    show i x⁻¹ ∈ R'
    rw [map_inv₀]; exact h1.2.2
  · right
    have e : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    refine ⟨show i (1 - x) ∈ R' by rw [e]; exact h1.1, fun h0 => h1.2.1 (by rw [← e, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ R'
    rw [map_inv₀, e]; exact h1.2.2

theorem principalIdeal_pow (T : K') (M : ℕ) : (principalIdeal (T ^ M) : Desingularization.LogRegularModels.IdealSheaf k K') = powIdeal (principalIdeal T) M := by
  funext R
  unfold principalIdeal powIdeal Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem pullAlong_eq_spanIn_image (hVar : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R₀ : Subalgebra k K} (h0 : R₀ ∈ X)
    {R' : Subalgebra k K'} (hl : BirationalAlgebra.IsLocalSubalgebra R') (hd : Desingularization.LogRegularModels.Dominates R' (R₀.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R₀) := by
  unfold pullAlong
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, d, f, hf, rfl⟩
    have := hVar.dom_eq hX hR h0 (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i d) (dominates_comap_of_dominates_map i hd)
    subst this; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨R₀, h0, hd, f, hf, rfl⟩

theorem isLocalSubalgebra_of_mem_isNormalVariety (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hVar : BirationalAlgebra.NormalVarietyProperties k) {Y : Desingularization.LogRegularModels.Model k K'} (hY : Desingularization.LogRegularModels.IsNormalVariety Y) {R : Subalgebra k K'}
    (h : R ∈ Y) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVar.pt hY h
  exact (hB.spec_iff.1 hRA).1

theorem pullback_pullAlong_eq_of_isNormalVariety (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hVar : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} {Y : Desingularization.LogRegularModels.Model k K'}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hY : Desingularization.LogRegularModels.IsNormalVariety Y) {R₀ : Subalgebra k K} {R'' R' : Subalgebra k K'} (h0 : R₀ ∈ X)
    (h'' : R'' ∈ Y) (d'' : Desingularization.LogRegularModels.Dominates R'' (R₀.map i)) (hl : BirationalAlgebra.IsLocalSubalgebra R') (hd : Desingularization.LogRegularModels.Dominates R' R'') (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback Y (pullAlong i X J) R' = pullAlong i X J R' := by
  rw [hI.pull_at hY h'' hl hd, pullAlong_eq_spanIn_image i hVar hX h0 (isLocalSubalgebra_of_mem_isNormalVariety hB hVar hY h'') d'' J,
    pullAlong_eq_spanIn_image i hVar hX h0 hl (dominates_trans hd d'') J]
  unfold Desingularization.LogRegularModels.spanIn; rw [span_coe_span_of_le hd.1]

end

section
variable [Desingularization.PerfectBaseField k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_mem_space (hc : IsOneVariableCube A B i T N) {R'' : Subalgebra k B.K} (h : R'' ∈ B.space) :
    ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R'' (R₀.map i) := by
  have h' := h
  change R'' ∈ B.F.X at h'
  rw [hc.X_eq] at h'
  obtain ⟨R₀, h0, d, -⟩ := h'
  exact ⟨R₀, h0, d⟩

theorem pullback_pullAlong_eq_of_isOneVariableCube (L : LocalAlgebraInputs k) (hc : IsOneVariableCube A B i T N) {R' : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Desingularization.LogRegularModels.Dominates R' R'') (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) R' = pullAlong i A.space J R' := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_mem_space hc h''
  exact pullback_pullAlong_eq_of_isNormalVariety i L.base L.idls L.var A.F.var B.F.var h0 h'' d'' hl d J

theorem exists_pullAlong_eq_spanIn_image_of_isOneVariableCube (L : LocalAlgebraInputs k) (hc : IsOneVariableCube A B i T N) {R' : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Desingularization.LogRegularModels.Dominates R' R'') : ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R₀.map i) ∧
      ∀ J : Desingularization.LogRegularModels.IdealSheaf k A.K, pullAlong i A.space J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R₀) := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_mem_space hc h''
  exact ⟨R₀, h0, dominates_trans d d'', fun J => pullAlong_eq_spanIn_image i L.var A.F.var h0 hl (dominates_trans d d'') J⟩

end
end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
