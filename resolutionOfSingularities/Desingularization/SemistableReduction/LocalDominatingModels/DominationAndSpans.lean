import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.SemistableReduction.LogChartAlgebra.ProperBirational
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.IsCubeOfComp
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem inj (i : K →ₐ[k] K') : Function.Injective i := i.toRingHom.injective

theorem isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} :
    Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨y, hy, hy'⟩ := Subalgebra.mem_map.1 h1
    obtain ⟨z, hz, hz'⟩ := Subalgebra.mem_map.1 h3
    have e1 : y = x := inj i hy'
    rw [← map_inv₀] at hz'
    have e2 : z = x⁻¹ := inj i hz'
    subst e1 e2
    exact ⟨hy, fun h => h2 (by rw [h, map_zero]), hz⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Subalgebra.mem_map.2 ⟨x, h1, rfl⟩, fun h => h2 (inj i (by rw [h, map_zero])), ?_⟩
    rw [← map_inv₀]
    exact Subalgebra.mem_map.2 ⟨_, h3, rfl⟩

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} :
    Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (inj i (by rw [h, map_zero])), ?_⟩
    rw [← map_inv₀]
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show i x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalAlgebra.IsLocalSubalgebra R') : BirationalAlgebra.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i).2 h1)
  · right
    apply (isUnitIn_comap_iff i).2
    rw [map_sub, map_one]
    exact h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hd : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => hd.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hnu⟩
  have hm : i x ∈ R.map i := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have h2 : i x ∈ Desingularization.LogRegularModels.nonUnits R' := hd.2 ⟨hm, fun hu => hnu ((isUnitIn_map_iff i).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i).1 hu)⟩

theorem dominates_map (i : K →ₐ[k] K') {R S : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates S R) :
    Desingularization.LogRegularModels.Dominates (S.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono hd.1, ?_⟩
  rintro y ⟨hy, hnu⟩
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
  have hS : x ∈ Desingularization.LogRegularModels.nonUnits S := hd.2 ⟨hx, fun hu => hnu ((isUnitIn_map_iff i).2 hu)⟩
  exact ⟨Subalgebra.mem_map.2 ⟨x, hS.1, rfl⟩, fun hu => hS.2 ((isUnitIn_map_iff i).1 hu)⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hd : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact hd.1 hx
  · rintro y ⟨hy, hnu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    have hc : x ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i) := hd.2 ⟨hx, fun hu => hnu ((isUnitIn_map_iff i).2 hu)⟩
    exact ⟨hc.1, fun hu => hc.2 ((isUnitIn_comap_iff i).2 hu)⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) : Desingularization.LogRegularModels.Dominates R'' R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem pullAlong_eq_spanIn_image (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (i : K →ₐ[k] K') {R : Subalgebra k K}
    {R' : Subalgebra k K'} (hR : R ∈ X) (hL : BirationalAlgebra.IsLocalSubalgebra R') (hd : Desingularization.LogRegularModels.Dominates R' (R.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R) := by
  unfold pullAlong
  congr 1
  ext g
  constructor
  · rintro ⟨R₁, h1, d1, f, hf, rfl⟩
    have e : R₁ = R := hV.dom_eq hX h1 hR (isLocalSubalgebra_comap i hL) (dominates_comap_of_dominates_map i d1) (dominates_comap_of_dominates_map i hd)
    subst e
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, hd, f, hf, rfl⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem spanIn_eq_self_of_isCoherentIdeal (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R}
    (hR : R ∈ X) : Desingularization.LogRegularModels.spanIn R (J R) = J R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAX
  rw [hS R hRA, spanIn_spanIn]

theorem normalization_eq_self_of_isNormal (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hN : IsNormal R) : Desingularization.LogRegularModels.normalization R = R :=
  le_antisymm (NormalizedBlowupChartDescription.normalize_le hB le_rfl hN) (NormalizedBlowupChartDescription.le_normalize R)

end
end Desingularization.SemistableReduction.Cubes.IsCubeOfComp
