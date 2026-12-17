import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FrameOfChain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialIdealSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra vk.integer K'} (h : Dominates R S) (h' : Dominates S T) : Dominates R T :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem dominates_comap {R' : Subalgebra vk.integer K'} {R₁ : Subalgebra vk.integer K} (h : Dominates R' (R₁.map (i.restrictScalars vk.integer))) :
    Dominates (R'.comap (i.restrictScalars vk.integer)) R₁ := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x hx => ⟨h.1 ⟨x, hx.1, rfl⟩, fun hu => ?_⟩⟩
  have hn : i x ∈ nonunitsIn (R₁.map (i.restrictScalars vk.integer)) := by
    refine ⟨⟨x, hx.1, rfl⟩, fun hu' => hx.2 ⟨hx.1, hu.2.1, ?_⟩⟩
    obtain ⟨y, hy, e⟩ := hu'.2.2
    rw [← map_inv₀] at e
    rw [← i.toRingHom.injective e]
    exact hy
  refine (h.2 hn).2 ⟨hu.1, fun h0 => hu.2.1 (i.toRingHom.injective (by rw [map_zero]; exact h0)), ?_⟩
  rw [← map_inv₀]
  exact hu.2.2

theorem isLocalSubalgebra_comap {R' : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra R') : CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, fun h0 => h1.2.1 (by rw [h0, map_zero]), ?_⟩
    show i x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h1.2.2
  · right
    have e : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    refine ⟨show i (1 - x) ∈ R' by rw [e]; exact h1.1, fun h0 => h1.2.1 (by rw [← e, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ R'
    rw [map_inv₀, e]
    exact h1.2.2

theorem principalIdeal_pow (T : K') (M : ℕ) : (principalIdeal (T ^ M) : IdealSheaf vk K') = idealPow (principalIdeal T) M := by
  funext R
  unfold principalIdeal idealPow span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem pullbackIdeal_eq_span_image (hVar : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀ : Subalgebra vk.integer K} (h0 : R₀ ∈ X)
    {R' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (hd : Dominates R' (R₀.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullbackIdeal i X J R' = span R' (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, d, f, hf, rfl⟩
    have := hVar.dom_eq hX hR h0 (isLocalSubalgebra_comap i hl) (dominates_comap i d) (dominates_comap i hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h0, hd, f, hf, rfl⟩

theorem isLocalSubalgebra_of_mem_variety (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) {Y : ModelSpace vk K'} (hY : IsSeparatedVariety Y) {R : Subalgebra vk.integer K'}
    (h : R ∈ Y) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVar.pt hY h
  exact (hB.spec_iff.1 hRA).1

theorem pullback_pullbackIdeal_eq (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} {Y : ModelSpace vk K'}
    (hX : IsSeparatedVariety X) (hY : IsSeparatedVariety Y) {R₀ : Subalgebra vk.integer K} {R'' R' : Subalgebra vk.integer K'} (h0 : R₀ ∈ X)
    (h'' : R'' ∈ Y) (d'' : Dominates R'' (R₀.map (i.restrictScalars vk.integer))) (hl : CommutativeAlgebra.IsLocalSubalgebra R') (hd : Dominates R' R'') (J : IdealSheaf vk K) :
    pullback Y (pullbackIdeal i X J) R' = pullbackIdeal i X J R' := by
  rw [hI.pull_at hY h'' hl hd, pullbackIdeal_eq_span_image i hVar hX h0 (isLocalSubalgebra_of_mem_variety hB hVar hY h'') d'' J,
    pullbackIdeal_eq_span_image i hVar hX h0 hl (dominates_trans hd d'') J]
  unfold span
  rw [span_span_of_le hd.1]

end

section
variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isCubeInOneVariable (hc : IsCubeInOneVariable A B i T N) {R'' : Subalgebra vk.integer B.K} (h : R'' ∈ B.variety) :
    ∃ R₀ ∈ A.variety, Dominates R'' (R₀.map (i.restrictScalars vk.integer)) := by
  have h' := h
  change R'' ∈ B.F.X at h'
  rw [hc.X_eq] at h'
  obtain ⟨R₀, h0, d, -⟩ := h'
  exact ⟨R₀, h0, d⟩

theorem pullback_pullbackIdeal_eq_of_isCubeInOneVariable (L : AlgebraicLemmas vk) (hc : IsCubeInOneVariable A B i T N) {R' : Subalgebra vk.integer B.K} (hl : CommutativeAlgebra.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.variety, Dominates R' R'') (J : IdealSheaf vk A.K) : pullback B.variety (pullbackIdeal i A.variety J) R' = pullbackIdeal i A.variety J R' := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_isCubeInOneVariable hc h''
  exact pullback_pullbackIdeal_eq i L.base L.idls L.var A.F.var B.F.var h0 h'' d'' hl d J

theorem exists_pullbackIdeal_eq_span_of_isCubeInOneVariable (L : AlgebraicLemmas vk) (hc : IsCubeInOneVariable A B i T N) {R' : Subalgebra vk.integer B.K} (hl : CommutativeAlgebra.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.variety, Dominates R' R'') : ∃ R₀ ∈ A.variety, Dominates R' (R₀.map (i.restrictScalars vk.integer)) ∧
      ∀ J : IdealSheaf vk A.K, pullbackIdeal i A.variety J R' = span R' (i '' J R₀) := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_isCubeInOneVariable hc h''
  exact ⟨R₀, h0, dominates_trans d d'', fun J => pullbackIdeal_eq_span_image i L.var A.F.var h0 hl (dominates_trans d d'') J⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
