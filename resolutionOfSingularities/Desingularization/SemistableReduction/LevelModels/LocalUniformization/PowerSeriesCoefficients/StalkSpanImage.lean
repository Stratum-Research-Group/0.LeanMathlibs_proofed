import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallValuationRingCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  Submodule.span_mono h

lemma span_subset_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) : span R S ⊆ span R T :=
  Submodule.span_le.mpr h

lemma span_subset_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : span R S ⊆ span R' S :=
  fun _ hx => span_span_subset h (mem_span_of_mem hx)

lemma span_span_eq {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} :
    span R' (span R S) = span R' S :=
  Set.Subset.antisymm (span_span_subset h) (span_mono (fun _ hx => mem_span_of_mem hx))

def mulLeftComp (i : K →ₐ[k] K') (c : K') : K →+ K' := (AddMonoidHom.mulLeft c).comp i.toRingHom.toAddMonoidHom

lemma mulLeftComp_apply (i : K →ₐ[k] K') (c : K') (x : K) : mulLeftComp i c x = c * i x := rfl

lemma mulLeftComp_mul (i : K →ₐ[k] K') (c : K') (r y : K) : mulLeftComp i c (r * y) = i r * mulLeftComp i c y := by
  simp only [mulLeftComp_apply, map_mul]; ring

lemma apply_mem_span_image (i : K →ₐ[k] K') (φ : K →+ K') (hφ : ∀ r y, φ (r * y) = i r * φ y)
    {R : Subalgebra vk.integer K} {O : Subalgebra vk.integer K'} (h : R ≤ O.comap (i.restrictScalars vk.integer)) {S : Set K} {x : K}
    (hx : x ∈ span R S) : φ x ∈ span O (φ '' S) := by
  unfold span at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : φ (r • y) = i (r : K) * φ y := by rw [← hφ]; rfl
    rw [e]
    have hr : i (r : K) ∈ O := h r.2
    have := Submodule.smul_mem (Submodule.span O (φ '' S)) (⟨i r, hr⟩ : O) hy
    rwa [Subalgebra.smul_def] at this

lemma span_image_span_of_semilinear (i : K →ₐ[k] K') (φ : K →+ K') (hφ : ∀ r y, φ (r * y) = i r * φ y)
    {R : Subalgebra vk.integer K} {O : Subalgebra vk.integer K'} (h : R ≤ O.comap (i.restrictScalars vk.integer)) {S : Set K} :
    span O (φ '' span R S) = span O (φ '' S) := by
  apply Set.Subset.antisymm
  · apply span_subset_of_subset_span; rintro _ ⟨x, hx, rfl⟩; exact apply_mem_span_image i φ hφ h hx
  · apply span_mono; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_span_of_mem hx, rfl⟩

lemma span_image_span (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {O : Subalgebra vk.integer K'} (h : R ≤ O.comap (i.restrictScalars vk.integer))
    {S : Set K} : span O (i '' span R S) = span O (i '' S) :=
  span_image_span_of_semilinear i i.toRingHom.toAddMonoidHom (fun r y => map_mul i r y) h

lemma span_image_mul_map_span (i : K →ₐ[k] K') (c : K') {R : Subalgebra vk.integer K} {O : Subalgebra vk.integer K'}
    (h : R ≤ O.comap (i.restrictScalars vk.integer)) {S : Set K} :
    span O ((fun y => c * i y) '' span R S) = span O ((fun y => c * i y) '' S) :=
  span_image_span_of_semilinear i (mulLeftComp i c) (mulLeftComp_mul i c) h

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl ((isUnitIn_comap_iff i).mpr hu)
  · right; apply (isUnitIn_comap_iff i).mpr; rwa [map_sub, map_one]

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma pullback_eq_span_of_le (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W)
    (hJ : IsCoherentIdealSheaf W J) {R₀ S : Subalgebra vk.integer K} (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hle : R₀ ≤ S) :
    pullback W J S = span S (J R₀) := by
  obtain ⟨R₂, ⟨hs, hd⟩, -⟩ := hB.centre hS hle
  obtain ⟨hR₂, hle2⟩ := (hV.gen hW hR₀).mp hs
  rw [hI.pull_at hW hR₂ hS hd, hI.gen hW hJ hR₀ hR₂ hle2, span_span_eq hd.1]

lemma map_mem_span_image_stalk (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} {J : IdealSheaf vk K}
    (hX : IsSeparatedVariety X) (hJ : IsCoherentIdealSheaf X J) {R₀ R' : Subalgebra vk.integer K} (hR₀ : R₀ ∈ X) (hR' : R' ∈ X)
    {O : Subalgebra vk.integer K'} (hO : IsLocalSubalgebra (O.comap (i.restrictScalars vk.integer))) (h0 : R₀ ≤ O.comap (i.restrictScalars vk.integer)) (h1 : R' ≤ O.comap (i.restrictScalars vk.integer))
    {x : K} (hx : x ∈ J R') : i x ∈ span O (i '' J R₀) := by
  obtain ⟨R₂, ⟨hs2, hd2⟩, -⟩ := hB.centre hO h0
  obtain ⟨R₃, ⟨hs3, hd3⟩, -⟩ := hB.centre hO h1
  obtain ⟨hR₂, hle2⟩ := (hV.gen hX hR₀).mp hs2
  obtain ⟨hR₃, hle3⟩ := (hV.gen hX hR').mp hs3
  have e : R₂ = R₃ := hV.dom_eq hX hR₂ hR₃ hO hd2 hd3
  have hx3 : x ∈ J R₃ := by rw [hI.gen hX hJ hR' hR₃ hle3]; exact mem_span_of_mem hx
  rw [← e, hI.gen hX hJ hR₀ hR₂ hle2] at hx3
  exact map_mem_span_image i hd2.1 hx3

lemma span_eq_span_of_dominates_of_div_mem (hB : SpecLocalizationProperties vk) {O R' : Subalgebra vk.integer K'} (hO : IsValuationSubalgebra O) (hd : Dominates O R') {P₁ P₂ : Set K'}
    (hP₂ : P₂.Finite) (hne : P₂.Nonempty) {ω : K'} (hω : ω ∈ P₁) (hω0 : ω ≠ 0)
    (hq : ∀ w ∈ P₁ ∪ P₂, w / ω ∈ R') (heq : span O P₁ = span O P₂) :
    ∀ O' : Subalgebra vk.integer K', R' ≤ O' → span O' P₁ = span O' P₂ := by
  obtain ⟨y, hy, hyg⟩ := (hB.val hO).2.2 P₂ hP₂ hne
  have hωy : ω ∈ span O {y} := by rw [← hyg, ← heq]; exact mem_span_of_mem hω
  obtain ⟨r, hr, hre⟩ := mem_span_singleton.mp hωy
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hre; exact hω0 hre
  have hyω : y / ω ∈ R' := hq y (Or.inr hy)
  have hU : IsUnitIn R' (y / ω) := by
    by_contra hn
    have := hd.2 ⟨hyω, hn⟩
    apply this.2
    refine ⟨hd.1 hyω, div_ne_zero hy0 hω0, ?_⟩
    rw [inv_div, hre, mul_div_assoc, div_self hy0, mul_one]; exact hr
  have hωy' : ω / y ∈ R' := by have := hU.2.2; rwa [inv_div] at this
  intro O' hO'
  apply Set.Subset.antisymm
  · apply span_subset_of_subset_span
    intro w hw
    have e : w = (w / ω * (ω / y)) * y := by field_simp
    rw [e]
    exact mul_mem_span (hO' (R'.mul_mem (hq w (Or.inl hw)) hωy')) (mem_span_of_mem hy)
  · apply span_subset_of_subset_span
    intro w hw
    have e : w = (w / ω) * ω := by field_simp
    rw [e]
    exact mul_mem_span (hO' (hq w (Or.inr hw))) (mem_span_of_mem hω)

lemma le_comap_of_mem_spec_normalization (i : K →ₐ[k] K') {C R : Subalgebra vk.integer K} {R' O : Subalgebra vk.integer K'}
    (hR : R ∈ spec (GlobalPrincipalization.normalization C)) (hC : ∀ x ∈ C, i x ∈ R') (hN : IsNormal R') (hd : Dominates O R')
    (hRO : R ≤ O.comap (i.restrictScalars vk.integer)) : R ≤ R'.comap (i.restrictScalars vk.integer) := by
  have h1 : GlobalPrincipalization.normalization C ≤ R'.comap (i.restrictScalars vk.integer) := by
    unfold GlobalPrincipalization.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    show i x ∈ R'
    let φ : C →+* R' := (i.toRingHom.comp (algebraMap C K)).codRestrict R' (fun c => hC c c.2)
    have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap C K) := by ext; rfl
    exact hN _ (IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx)
  obtain ⟨p, _, rfl⟩ := hR
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact h1 hx
  · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
    have hbR : (b : K) ∈ localizationAt (GlobalPrincipalization.normalization C) p := Algebra.subset_adjoin (Or.inl b.2)
    have hbiR : (b : K)⁻¹ ∈ localizationAt (GlobalPrincipalization.normalization C) p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hib : i b ∈ R' := h1 b.2
    have hU : IsUnitIn R' (i b) := by
      by_contra hn
      have := hd.2 ⟨hib, hn⟩
      apply this.2
      refine ⟨hRO hbR, (map_ne_zero i).mpr hb0, ?_⟩
      rw [← map_inv₀]; exact hRO hbiR
    show i (b : K)⁻¹ ∈ R'
    rw [map_inv₀]; exact hU.2.2

lemma dominates_of_le_of_dominates {O R' R'' : Subalgebra vk.integer K'} (hd : Dominates O R') (hd2 : Dominates O R'') (hle : R'' ≤ R') :
    Dominates R' R'' := by
  refine ⟨hle, ?_⟩
  rintro x ⟨hx, hxu⟩
  exact ⟨hle hx, fun hu => (hd2.2 ⟨hx, hxu⟩).2 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
