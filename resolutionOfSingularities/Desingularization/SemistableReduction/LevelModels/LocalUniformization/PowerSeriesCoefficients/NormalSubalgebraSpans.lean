import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_le_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) {A O : Subalgebra vk.integer K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    GlobalPrincipalization.normalization A ≤ O := by
  unfold GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem isNormal_normalization (hB : SpecLocalizationProperties vk) (A : Subalgebra vk.integer K) : CommutativeAlgebra.IsNormal (GlobalPrincipalization.normalization A) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  rw [hB.normal_val]
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalization_le_of_isValuationSubalgebra hB hO hAO)

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : CommutativeAlgebra.IsNormal R) :
    GlobalPrincipalization.normalization A ≤ R := by
  unfold GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem normalization_mono (hB : SpecLocalizationProperties vk) {A A' : Subalgebra vk.integer K} (h : A ≤ A') :
    GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization A' :=
  normalization_le_of_isNormal hB (h.trans (le_normalization A')) (isNormal_normalization hB A')

theorem subset_span (R : Subalgebra vk.integer K) (T : Set K) : T ⊆ span R T :=
  Submodule.subset_span

theorem span_subset_span_of_subset_span {R : Subalgebra vk.integer K} {T U : Set K} (h : T ⊆ span R U) : span R T ⊆ span R U := by
  unfold span at h ⊢
  exact Submodule.span_le.mpr h

theorem span_mono_subalgebra {R R₂ : Subalgebra vk.integer K} (h : R ≤ R₂) (T : Set K) : span R T ⊆ span R₂ T := by
  intro x hx
  unfold span at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ a

theorem span_span_of_le {R R₂ : Subalgebra vk.integer K} (h : R ≤ R₂) (T : Set K) :
    span R₂ (span R T) = span R₂ T := by
  apply Set.Subset.antisymm
  · exact span_subset_span_of_subset_span (span_mono_subalgebra h T)
  · exact span_subset_span_of_subset_span (fun x hx => subset_span R₂ _ (subset_span R T hx))

theorem mem_span_singleton {R : Subalgebra vk.integer K} {g x : K} : x ∈ span R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem image_span_subset_span_image (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R₂ : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ R₂)
    (T : Set K) : i '' span R T ⊆ span R₂ (i '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold span at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have : i (r • x) = (⟨i r, h ⟨r, r.2, rfl⟩⟩ : R₂) • i x := by
      show i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ a

theorem span_image_span (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R₂ : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ R₂)
    (T : Set K) : span R₂ (i '' span R T) = span R₂ (i '' T) := by
  apply Set.Subset.antisymm
  · exact span_subset_span_of_subset_span (image_span_subset_span_image i h T)
  · exact span_subset_span_of_subset_span (fun x hx => subset_span R₂ _ (Set.image_mono (subset_span R T) hx))

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra vk.integer K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} (hx : x ∈ R) (h : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x)) :
    IsUnitIn R x := by
  obtain ⟨-, h0, b, hb, hbe⟩ := h
  refine ⟨hx, ?_, ?_⟩
  · intro hx0; apply h0; rw [hx0, map_zero]
  · have : x⁻¹ = b := by
      apply i.toRingHom.injective
      show i x⁻¹ = i b
      rw [map_inv₀]; exact hbe.symm
    rw [this]; exact hb

theorem isUnitIn_comap_of_isUnitIn_apply (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn R' (i x)) :
    IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; apply h.2.1; simp [h0]
  · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2

theorem isUnitIn_apply_of_isUnitIn_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) x) :
    IsUnitIn R' (i x) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  · rw [← map_inv₀]; exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left; exact isUnitIn_comap_of_isUnitIn_apply i h1
  · right
    have : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    rw [← this] at h1
    exact isUnitIn_comap_of_isUnitIn_apply i h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates R' (R.map (i.restrictScalars vk.integer))) :
    Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hm : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := ⟨⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_isUnitIn_map i hx hu)⟩
  obtain ⟨hx', hnu'⟩ := h.2 hm
  exact ⟨hx', fun hu => hnu' (isUnitIn_apply_of_isUnitIn_comap i hu)⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (h : Dominates (R'.comap (i.restrictScalars vk.integer)) R) : Dominates R' (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hnu⟩
    have hm : x ∈ nonunitsIn R := ⟨hx, fun hu => hnu (isUnitIn_map i hu)⟩
    obtain ⟨hx', hnu'⟩ := h.2 hm
    exact ⟨hx', fun hu => hnu' (isUnitIn_comap_of_isUnitIn_apply i hu)⟩

theorem isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsNormal R') : CommutativeAlgebra.IsNormal (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  let φ : (R'.comap (i.restrictScalars vk.integer)) →ₐ[vk.integer] R' :=
    ((i.restrictScalars vk.integer).comp (R'.comap (i.restrictScalars vk.integer)).val).codRestrict R' (fun z => z.2)
  have hc : (algebraMap R' K').comp φ.toRingHom = i.toRingHom.comp (algebraMap (R'.comap (i.restrictScalars vk.integer)) K) := by
    ext z; rfl
  exact h (i x) (hx.map_of_comp_eq φ.toRingHom i.toRingHom hc)

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_and_isNormal_of_mem (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} {R : Subalgebra vk.integer K} (hW : IsSeparatedVariety W)
    (hR : R ∈ W) : IsLocalSubalgebra R ∧ CommutativeAlgebra.IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have := hB.pt ⟨A, hA, hRA⟩
  exact ⟨this.1, this.2.1⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup
