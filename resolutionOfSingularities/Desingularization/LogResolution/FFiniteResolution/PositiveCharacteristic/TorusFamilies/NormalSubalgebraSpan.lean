import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeBlowupLiesOver
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    GlobalPresentations.normalization A ≤ O := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem isNormal_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) : BirationalSubalgebras.IsNormal (GlobalPresentations.normalization A) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  rw [hB.normal_val]
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalization_le_of_isValuationSubalgebra hB hO hAO)

theorem normalization_le_of_isNormal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalSubalgebras.IsNormal R) :
    GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem normalization_mono (hB : SubalgebraSpecProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization A' :=
  normalization_le_of_isNormal hB (h.trans (le_normalization A')) (isNormal_normalization hB A')

theorem subset_spanIn (R : Subalgebra k K) (T : Set K) : T ⊆ spanIn R T :=
  Submodule.subset_span

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {T U : Set K} (h : T ⊆ spanIn R U) : spanIn R T ⊆ spanIn R U := by
  unfold spanIn at h ⊢
  exact Submodule.span_le.mpr h

theorem spanIn_mono_subalgebra {R R₂ : Subalgebra k K} (h : R ≤ R₂) (T : Set K) : spanIn R T ⊆ spanIn R₂ T := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ a

theorem spanIn_spanIn_of_le {R R₂ : Subalgebra k K} (h : R ≤ R₂) (T : Set K) :
    spanIn R₂ (spanIn R T) = spanIn R₂ T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_mono_subalgebra h T)
  · exact spanIn_subset_of_subset_spanIn (fun x hx => subset_spanIn R₂ _ (subset_spanIn R T hx))

theorem mem_spanIn_singleton {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem image_spanIn_subset (i : K →ₐ[k] K') {R : Subalgebra k K} {R₂ : Subalgebra k K'} (h : R.map i ≤ R₂)
    (T : Set K) : i '' spanIn R T ⊆ spanIn R₂ (i '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have e : i (r • x) = (⟨i r, h ⟨r, r.2, rfl⟩⟩ : R₂) • i x := by
      show i ((r : K) * x) = i r * i x
      rw [map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ a

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R₂ : Subalgebra k K'} (h : R.map i ≤ R₂)
    (T : Set K) : spanIn R₂ (i '' spanIn R T) = spanIn R₂ (i '' T) := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (image_spanIn_subset i h T)
  · exact spanIn_subset_of_subset_spanIn (fun x hx => subset_spanIn R₂ _ (Set.image_mono (subset_spanIn R T) hx))

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0
  exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_of_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : IsUnitIn (R.map i) (i x)) :
    IsUnitIn R x := by
  obtain ⟨-, h0, b, hb, hbe⟩ := h
  refine ⟨hx, ?_, ?_⟩
  · intro hx0
    apply h0
    rw [hx0, map_zero]
  · have e : x⁻¹ = b := by
      apply i.toRingHom.injective
      show i x⁻¹ = i b
      rw [map_inv₀]
      exact hbe.symm
    rw [e]
    exact hb

theorem isUnitIn_comap_of_apply (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : IsUnitIn R' (i x)) :
    IsUnitIn (R'.comap i) x := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0
    apply h.2.1
    simp [h0]
  · show i x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h.2.2

theorem isUnitIn_apply_of_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} (h : IsUnitIn (R'.comap i) x) :
    IsUnitIn R' (i x) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro h0
    exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
  · rw [← map_inv₀]
    exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    exact isUnitIn_comap_of_apply i h1
  · right
    have e : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    rw [← e] at h1
    exact isUnitIn_comap_of_apply i h1

theorem dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  have hm : i x ∈ nonUnitsIn (R.map i) := ⟨⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_map i hx hu)⟩
  obtain ⟨hx', hnu'⟩ := h.2 hm
  exact ⟨hx', fun hu => hnu' (isUnitIn_apply_of_comap i hu)⟩

theorem dominates_map_of_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h.1 hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hnu⟩
    have hm : x ∈ nonUnitsIn R := ⟨hx, fun hu => hnu (isUnitIn_map i hu)⟩
    obtain ⟨hx', hnu'⟩ := h.2 hm
    exact ⟨hx', fun hu => hnu' (isUnitIn_comap_of_apply i hu)⟩

theorem isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsNormal R') : BirationalSubalgebras.IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →ₐ[k] R' := (i.comp (R'.comap i).val).codRestrict R' (fun z => z.2)
  have hc : (algebraMap R' K').comp φ.toRingHom = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext z
    rfl
  exact h (i x) (hx.map_of_comp_eq φ.toRingHom i.toRingHom hc)

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isLocalSubalgebra_and_isNormal_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W)
    (hR : R ∈ W) : IsLocalSubalgebra R ∧ BirationalSubalgebras.IsNormal R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have hp := hB.pt ⟨A, hA, hRA⟩
  exact ⟨hp.1, hp.2.1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeBlowupLiesOver
