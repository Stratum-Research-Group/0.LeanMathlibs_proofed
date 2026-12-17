import Desingularization.SemistableReduction.SeriesFamilies.WallValuationCenters
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_le.mpr h

lemma spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S :=
  fun _ hx => spanIn_spanIn_subset h (mem_spanIn_of_mem hx)

lemma spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S :=
  Set.Subset.antisymm (spanIn_spanIn_subset h) (spanIn_mono (fun _ hx => mem_spanIn_of_mem hx))

def scaledMap (i : K →ₐ[k] K') (c : K') : K →+ K' := (AddMonoidHom.mulLeft c).comp i.toRingHom.toAddMonoidHom

lemma scaledMap_apply (i : K →ₐ[k] K') (c : K') (x : K) : scaledMap i c x = c * i x := rfl

lemma scaledMap_mul (i : K →ₐ[k] K') (c : K') (r y : K) : scaledMap i c (r * y) = i r * scaledMap i c y := by
  simp only [scaledMap_apply, map_mul]; ring

lemma apply_mem_spanIn_image_of_map_mul (i : K →ₐ[k] K') (φ : K →+ K') (hφ : ∀ r y, φ (r * y) = i r * φ y)
    {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i) {S : Set K} {x : K}
    (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) : φ x ∈ Desingularization.LogRegularModels.spanIn O (φ '' S) := by
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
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

lemma spanIn_image_spanIn_of_map_mul (i : K →ₐ[k] K') (φ : K →+ K') (hφ : ∀ r y, φ (r * y) = i r * φ y)
    {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i) {S : Set K} :
    Desingularization.LogRegularModels.spanIn O (φ '' Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn O (φ '' S) := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn; rintro _ ⟨x, hx, rfl⟩; exact apply_mem_spanIn_image_of_map_mul i φ hφ h hx
  · apply spanIn_mono; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_spanIn_of_mem hx, rfl⟩

lemma spanIn_image_spanIn_algHom (i : K →ₐ[k] K') {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i)
    {S : Set K} : Desingularization.LogRegularModels.spanIn O (i '' Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn O (i '' S) :=
  spanIn_image_spanIn_of_map_mul i i.toRingHom.toAddMonoidHom (fun r y => map_mul i r y) h

lemma spanIn_image_spanIn_mul_algHom (i : K →ₐ[k] K') (c : K') {R : Subalgebra k K} {O : Subalgebra k K'}
    (h : R ≤ O.comap i) {S : Set K} :
    Desingularization.LogRegularModels.spanIn O ((fun y => c * i y) '' Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn O ((fun y => c * i y) '' S) :=
  spanIn_image_spanIn_of_map_mul i (scaledMap i c) (scaledMap_mul i c) h

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl ((isUnit_comap_iff i).mpr hu)
  · right; apply (isUnit_comap_iff i).mpr; rwa [map_sub, map_one]

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma pull_eq_spanIn_stalk_of_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R₀ S : Subalgebra k K} (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hle : R₀ ≤ S) :
    Desingularization.LogRegularModels.pullback W J S = Desingularization.LogRegularModels.spanIn S (J R₀) := by
  obtain ⟨R₂, ⟨hs, hd⟩, -⟩ := hB.centre hS hle
  obtain ⟨hR₂, hle2⟩ := (hV.gen hW hR₀).mp hs
  rw [hI.pull_at hW hR₂ hS hd, hI.gen hW hJ hR₀ hR₂ hle2, spanIn_spanIn_of_le hd.1]

lemma algHom_mem_spanIn_image_stalk (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ X) (hR' : R' ∈ X)
    {O : Subalgebra k K'} (hO : IsLocalSubalgebra (O.comap i)) (h0 : R₀ ≤ O.comap i) (h1 : R' ≤ O.comap i)
    {x : K} (hx : x ∈ J R') : i x ∈ Desingularization.LogRegularModels.spanIn O (i '' J R₀) := by
  obtain ⟨R₂, ⟨hs2, hd2⟩, -⟩ := hB.centre hO h0
  obtain ⟨R₃, ⟨hs3, hd3⟩, -⟩ := hB.centre hO h1
  obtain ⟨hR₂, hle2⟩ := (hV.gen hX hR₀).mp hs2
  obtain ⟨hR₃, hle3⟩ := (hV.gen hX hR').mp hs3
  have e : R₂ = R₃ := hV.dom_eq hX hR₂ hR₃ hO hd2 hd3
  have hx3 : x ∈ J R₃ := by rw [hI.gen hX hJ hR' hR₃ hle3]; exact mem_spanIn_of_mem hx
  rw [← e, hI.gen hX hJ hR₀ hR₂ hle2] at hx3
  exact map_mem_spanIn_image i hd2.1 hx3

lemma spanIn_eq_spanIn_of_le_of_div_mem (hB : SubalgebraSpectrumProperties k) {O R' : Subalgebra k K'} (hO : IsValuationSubalgebra O) (hd : Desingularization.LogRegularModels.Dominates O R') {P₁ P₂ : Set K'}
    (hP₂ : P₂.Finite) (hne : P₂.Nonempty) {ω : K'} (hω : ω ∈ P₁) (hω0 : ω ≠ 0)
    (hq : ∀ w ∈ P₁ ∪ P₂, w / ω ∈ R') (heq : Desingularization.LogRegularModels.spanIn O P₁ = Desingularization.LogRegularModels.spanIn O P₂) :
    ∀ O' : Subalgebra k K', R' ≤ O' → Desingularization.LogRegularModels.spanIn O' P₁ = Desingularization.LogRegularModels.spanIn O' P₂ := by
  obtain ⟨y, hy, hyg⟩ := (hB.val hO).2.2 P₂ hP₂ hne
  have hωy : ω ∈ Desingularization.LogRegularModels.spanIn O {y} := by rw [← hyg, ← heq]; exact mem_spanIn_of_mem hω
  obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.mp hωy
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hre; exact hω0 hre
  have hyω : y / ω ∈ R' := hq y (Or.inr hy)
  have hU : Desingularization.LogRegularModels.IsUnitIn R' (y / ω) := by
    by_contra hn
    have := hd.2 ⟨hyω, hn⟩
    apply this.2
    refine ⟨hd.1 hyω, div_ne_zero hy0 hω0, ?_⟩
    rw [inv_div, hre, mul_div_assoc, div_self hy0, mul_one]; exact hr
  have hωy' : ω / y ∈ R' := by have := hU.2.2; rwa [inv_div] at this
  intro O' hO'
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro w hw
    have e : w = (w / ω * (ω / y)) * y := by field_simp
    rw [e]
    exact mul_mem_spanIn (hO' (R'.mul_mem (hq w (Or.inl hw)) hωy')) (mem_spanIn_of_mem hy)
  · apply spanIn_subset_of_subset_spanIn
    intro w hw
    have e : w = (w / ω) * ω := by field_simp
    rw [e]
    exact mul_mem_spanIn (hO' (hq w (Or.inr hw))) (mem_spanIn_of_mem hω)

lemma le_comap_of_mem_spec_normalize (i : K →ₐ[k] K') {C R : Subalgebra k K} {R' O : Subalgebra k K'}
    (hR : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization C)) (hC : ∀ x ∈ C, i x ∈ R') (hN : IsNormal R') (hd : Desingularization.LogRegularModels.Dominates O R')
    (hRO : R ≤ O.comap i) : R ≤ R'.comap i := by
  have h1 : Desingularization.LogRegularModels.normalization C ≤ R'.comap i := by
    unfold Desingularization.LogRegularModels.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    show i x ∈ R'
    let φ : C →+* R' := (i.toRingHom.comp (algebraMap C K)).codRestrict R' (fun c => hC c c.2)
    have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap C K) := by ext; rfl
    exact hN _ (IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx)
  obtain ⟨p, _, rfl⟩ := hR
  unfold Desingularization.LogRegularModels.localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact h1 hx
  · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
    have hbR : (b : K) ∈ Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization C) p := Algebra.subset_adjoin (Or.inl b.2)
    have hbiR : (b : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization C) p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hib : i b ∈ R' := h1 b.2
    have hU : Desingularization.LogRegularModels.IsUnitIn R' (i b) := by
      by_contra hn
      have := hd.2 ⟨hib, hn⟩
      apply this.2
      refine ⟨hRO hbR, (map_ne_zero i).mpr hb0, ?_⟩
      rw [← map_inv₀]; exact hRO hbiR
    show i (b : K)⁻¹ ∈ R'
    rw [map_inv₀]; exact hU.2.2

lemma dominates_of_le_of_dominates {O R' R'' : Subalgebra k K'} (hd : Desingularization.LogRegularModels.Dominates O R') (hd2 : Desingularization.LogRegularModels.Dominates O R'') (hle : R'' ≤ R') :
    Desingularization.LogRegularModels.Dominates R' R'' := by
  refine ⟨hle, ?_⟩
  rintro x ⟨hx, hxu⟩
  refine ⟨hle hx, fun hu => (hd2.2 ⟨hx, hxu⟩).2 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩⟩

end
end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
