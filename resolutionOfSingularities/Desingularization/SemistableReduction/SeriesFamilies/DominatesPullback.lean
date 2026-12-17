import Desingularization.SemistableReduction.SeriesFamilies.TorificationBlowupOnWall
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGoodOnWall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : i f ∈ R.map i ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i f) ↔ Desingularization.LogRegularModels.IsUnitIn R f := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [map_mem_map_iff, ← map_inv₀, map_mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (f : K) : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn R' (i f) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, map_ne_zero]

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalAlgebra.IsLocalSubalgebra R') : BirationalAlgebra.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 h1)
  · right
    rw [isUnitIn_comap_iff, map_sub, map_one]
    exact h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) :
    Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ((map_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ Desingularization.LogRegularModels.nonUnits R' :=
    h.2 ⟨(map_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map (hV : NormalVarietyProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R R₁ : Subalgebra k K} (hR : R ∈ X)
    (hR₁ : R₁ ∈ X) {R' : Subalgebra k K'} (hl : BirationalAlgebra.IsLocalSubalgebra R') (h : Desingularization.LogRegularModels.Dominates R' (R.map i))
    (h₁ : Desingularization.LogRegularModels.Dominates R' (R₁.map i)) : R₁ = R :=
  hV.dom_eq hX hR₁ hR (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h)

theorem pullAlong_eq_spanIn_image (hV : NormalVarietyProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    {R' : Subalgebra k K'} (hl : BirationalAlgebra.IsLocalSubalgebra R') (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R) := by
  unfold pullAlong
  congr 1
  ext g
  constructor
  · rintro ⟨R₀, h0, hd, f, hf, rfl⟩
    obtain rfl := eq_of_dominates_map hV i hX hR h0 hl h hd
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  ((hB.spec_iff).1 h).2.1

theorem isLocalSubalgebra_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : BirationalAlgebra.IsLocalSubalgebra R :=
  ((hB.spec_iff).1 h).1

theorem spanIn_spanIn {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  unfold Desingularization.LogRegularModels.spanIn
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span S T)
      (fun s hs => Submodule.subset_span hs)
      (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ hx' => ?_) hx
    have : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx'
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (g : K) : g ∈ Desingularization.LogRegularModels.spanIn R {g} :=
  Submodule.subset_span rfl

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {x : Subalgebra k K} {R : Subalgebra k K'} (h : x.map i ≤ R) (g : K) :
    Desingularization.LogRegularModels.spanIn R (i '' Desingularization.LogRegularModels.spanIn x {g}) = Desingularization.LogRegularModels.spanIn R {i g} := by
  unfold Desingularization.LogRegularModels.spanIn
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have e : i (a • g) = (⟨i a, h ((map_mem_map_iff i x a).2 a.2)⟩ : R) • i g := by
      simp [Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.span_le.2
      (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨g, mem_spanIn_singleton_self x g, rfl⟩))

theorem isLogRegular_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : Desingularization.LogRegularModels.IsLogRegular π R ↔ Desingularization.LogRegularModels.IsLogRegular π' R := by
  unfold Desingularization.LogRegularModels.IsLogRegular
  rw [h]

end Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGoodOnWall
