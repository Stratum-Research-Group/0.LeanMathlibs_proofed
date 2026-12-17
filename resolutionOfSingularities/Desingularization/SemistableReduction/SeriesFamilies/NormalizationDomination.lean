import Desingularization.SemistableReduction.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalize_le_of_isValuationSubalgebra (hB : SubalgebraSpectrumProperties k) {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    Desingularization.LogRegularModels.normalization A ≤ O := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem isNormal_normalize (hB : SubalgebraSpectrumProperties k) (A : Subalgebra k K) : BirationalAlgebra.IsNormal (Desingularization.LogRegularModels.normalization A) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  rw [hB.normal_val]
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalize_le_of_isValuationSubalgebra hB hO hAO)

theorem normalize_le_of_isNormal (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalAlgebra.IsNormal R) :
    Desingularization.LogRegularModels.normalization A ≤ R := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem normalize_mono (hB : SubalgebraSpectrumProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization A' :=
  normalize_le_of_isNormal hB (h.trans (le_normalize A')) (isNormal_normalize hB A')

theorem subset_spanIn (R : Subalgebra k K) (T : Set K) : T ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.subset_span

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T U : Set K} (h : T ⊆ Desingularization.LogRegularModels.spanIn R U) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R U := by
  unfold Desingularization.LogRegularModels.spanIn at h ⊢
  exact Submodule.span_le.mpr h

theorem spanIn_subset_spanIn_of_le {R R₂ : Subalgebra k K} (h : R ≤ R₂) (T : Set K) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R₂ T := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ a

theorem spanIn_spanIn_of_le {R R₂ : Subalgebra k K} (h : R ≤ R₂) (T : Set K) :
    Desingularization.LogRegularModels.spanIn R₂ (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R₂ T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset (spanIn_subset_spanIn_of_le h T)
  · exact spanIn_subset_of_subset (fun x hx => subset_spanIn R₂ _ (subset_spanIn R T hx))

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem image_spanIn_subset (i : K →ₐ[k] K') {R : Subalgebra k K} {R₂ : Subalgebra k K'} (h : R.map i ≤ R₂)
    (T : Set K) : i '' Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R₂ (i '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have : i (r • x) = (⟨i r, h ⟨r, r.2, rfl⟩⟩ : R₂) • i x := by
      show i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ a

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R₂ : Subalgebra k K'} (h : R.map i ≤ R₂)
    (T : Set K) : Desingularization.LogRegularModels.spanIn R₂ (i '' Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R₂ (i '' T) := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset (image_spanIn_subset i h T)
  · exact spanIn_subset_of_subset (fun x hx => subset_spanIn R₂ _ (Set.image_mono (subset_spanIn R T) hx))

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R₁ R₂) (h2 : Desingularization.LogRegularModels.Dominates R₂ R₃) :
    Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x)) :
    Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, h0, b, hb, hbe⟩ := h
  refine ⟨hx, ?_, ?_⟩
  · intro hx0; apply h0; rw [hx0, map_zero]
  · have : x⁻¹ = b := by
      apply i.toRingHom.injective
      show i x⁻¹ = i b
      rw [map_inv₀]; exact hbe.symm
    rw [this]; exact hb

theorem isUnitIn_comap_of_isUnitIn_apply (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R' (i x)) :
    Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; apply h.2.1; simp [h0]
  · show i x⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2

theorem isUnitIn_apply_of_isUnitIn_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x) :
    Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0; exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  · rw [← map_inv₀]; exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left; exact isUnitIn_comap_of_isUnitIn_apply i h1
  · right
    have : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    rw [← this] at h1
    exact isUnitIn_comap_of_isUnitIn_apply i h1

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) :
    Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hm : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := ⟨⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_isUnitIn_map i hx hu)⟩
  obtain ⟨hx', hnu'⟩ := h.2 hm
  exact ⟨hx', fun hu => hnu' (isUnitIn_apply_of_isUnitIn_comap i hu)⟩

theorem dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates (R'.comap i) R) : Desingularization.LogRegularModels.Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hnu⟩
    have hm : x ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hx, fun hu => hnu (isUnitIn_map i hu)⟩
    obtain ⟨hx', hnu'⟩ := h.2 hm
    exact ⟨hx', fun hu => hnu' (isUnitIn_comap_of_isUnitIn_apply i hu)⟩

theorem isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalAlgebra.IsNormal R') : BirationalAlgebra.IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →ₐ[k] R' := (i.comp (R'.comap i).val).codRestrict R' (fun z => z.2)
  have hc : (algebraMap R' K').comp φ.toRingHom = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext z; rfl
  exact h (i x) (hx.map_of_comp_eq φ.toRingHom i.toRingHom hc)

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_and_isNormal_of_mem_variety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hR : R ∈ W) : IsLocalSubalgebra R ∧ BirationalAlgebra.IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have := hB.pt ⟨A, hA, hRA⟩
  exact ⟨this.1, this.2.1⟩

end Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup
