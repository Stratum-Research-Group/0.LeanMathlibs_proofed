import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GoodOfTorificBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowupOnWall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : i f ∈ R.map (i.restrictScalars vk.integer) ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [mem_map_iff, ← map_inv₀, mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra vk.integer K') (f : K) : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn R' (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, map_ne_zero]

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra R') : CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 h1)
  · right
    rw [isUnitIn_comap_iff, map_sub, map_one]
    exact h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates R' (R.map (i.restrictScalars vk.integer))) :
    Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ((mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonunitsIn R' := h.2 ⟨(mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_trans {R R' R'' : Subalgebra vk.integer K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map (hV : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R R₁ : Subalgebra vk.integer K} (hR : R ∈ X)
    (hR₁ : R₁ ∈ X) {R' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (h : Dominates R' (R.map (i.restrictScalars vk.integer)))
    (h₁ : Dominates R' (R₁.map (i.restrictScalars vk.integer))) : R₁ = R :=
  hV.dom_eq hX hR₁ hR (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h)

theorem pullbackIdeal_eq_span_image_of_dominates (hV : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X)
    {R' : Subalgebra vk.integer K'} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (h : Dominates R' (R.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullbackIdeal i X J R' = span R' (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₀, h0, hd, f, hf, rfl⟩
    obtain rfl := eq_of_dominates_map hV i hX hR h0 hl h hd
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra vk.integer L) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : CommutativeAlgebra.IsLocalSubalgebra R :=
  ((hB.spec_iff).1 h).1

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span S (span R T) = span S T := by
  unfold span
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span S T) (fun s hs => Submodule.subset_span hs)
      (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ hx' => ?_) hx
    have : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx'
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_span_singleton_self (R : Subalgebra vk.integer K) (g : K) : g ∈ span R {g} :=
  Submodule.subset_span rfl

theorem span_image_span_singleton (i : K →ₐ[k] K') {x : Subalgebra vk.integer K} {R : Subalgebra vk.integer K'} (h : x.map (i.restrictScalars vk.integer) ≤ R) (g : K) :
    span R (i '' span x {g}) = span R {i g} := by
  unfold span
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have e : i (a • g) = (⟨i a, h ((mem_map_iff i x a).2 a.2)⟩ : R) • i g := by
      simp [Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨g, mem_span_singleton_self x g, rfl⟩))

theorem hasLogCoordinates_congr {π π' : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : π R = π' R) : HasLogCoordinates π R ↔ HasLogCoordinates π' R := by
  unfold HasLogCoordinates
  rw [h]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowupOnWall
