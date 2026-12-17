import Foliation.Curves.GlobalStep.SeminormWithSupport

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep IsLocalRing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem exists_pt_centred_of_lt {W : Model k K} (hW : IsNormalVariety W) {y ξ : Subalgebra k K} (hy : y ∈ W) (hξ : ξ ∈ W)
    (hle : y ≤ ξ) (hne : y ≠ ξ) : ∃ w : SeminormPoint k K, w.R = ξ ∧ w.HasCenter y := by
  classical
  have hξl : IsLocalSubalgebra ξ := FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW hξ
  obtain ⟨hyl, -, -, hyN, -, -, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt (FrameOfVariety.isPoint_of_mem_isVariety hW hy)
  have : IsLocalRing ξ := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 hξl
  have : IsLocalRing y := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 hyl
  have : IsNoetherianRing y := hyN
  have hspec : ξ ∈ spec y := ((ChartProperties.normalVarietyProperties k).gen hW hy).2 ⟨hξ, hle⟩
  have hlocOf : IsLocalizationOf y ξ := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hspec).2
  let φ : y →+* ResidueField ξ := (residue ξ).comp (Subalgebra.inclusion hle).toRingHom
  have hφ : ∀ (f : K) (hf : f ∈ y), φ ⟨f, hf⟩ = residue ξ ⟨f, hle hf⟩ := fun _ _ => rfl
  have hφ0 : ∀ (f : K) (hf : f ∈ y), φ ⟨f, hf⟩ = 0 ↔ ¬ IsUnitIn ξ f := by
    intro f hf
    rw [hφ, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr ((ChartProperties.subalgebraSpectrumProperties k).isU_iff ⟨f, hle hf⟩).symm
  let B : Subring (ResidueField ξ) := φ.range
  have : IsLocalRing B := IsLocalRing.of_surjective' φ.rangeRestrict φ.rangeRestrict_surjective
  have hFr : Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsFractionFieldOf B := by
    intro z
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective z
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocOf.2 x hx
    refine ⟨φ ⟨a, ha⟩, ⟨_, rfl⟩, φ ⟨b, hb⟩, ⟨_, rfl⟩, ?_, ?_⟩
    · rw [Ne, hφ0]; exact not_not.2 hbu
    · rw [hφ, hφ, ← map_mul]
      congr 1
      apply Subtype.ext
      show b * (a / b) = a
      field_simp [hbu.2.1]
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg y).1 hyN (maximalIdeal y)
  have hker : RingHom.ker φ ≤ maximalIdeal y := le_maximalIdeal (RingHom.ker_ne_top φ)
  have hnuB : ∀ g : y, g ∈ maximalIdeal y → ¬ IsUnit (φ.rangeRestrict g) := by
    intro g hg hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨h, rfl⟩ := φ.rangeRestrict_surjective b
    have hb' : φ g * φ h = 1 := congrArg Subtype.val hb
    have h1 : g * h - 1 ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_one, hb', sub_self]
    have hm1 : g * h - 1 ∈ maximalIdeal y := hker h1
    have hm2 : g * h ∈ maximalIdeal y := Ideal.mul_mem_right _ _ hg
    have h1m : (1 : y) ∈ maximalIdeal y := by
      have := Ideal.sub_mem _ hm2 hm1
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal y).ne_top ((Ideal.eq_top_iff_one _).2 h1m)
  obtain ⟨V₀, hBV₀, hl⟩ := (LocalSubring.mk B).exists_le_valuationSubring
  have hTm : ∀ g ∈ T, g ∈ maximalIdeal y := fun g hg => by rw [← hT]; exact Ideal.subset_span hg
  have hT0 : ∀ t ∈ T.image φ, V₀.valuation t < 1 := by
    intro t ht
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ht
    have hmem : (⟨φ g, hBV₀ ⟨g, rfl⟩⟩ : V₀) ∈ maximalIdeal V₀ := fun hu => hnuB g (hTm g hg) (hl.1 _ hu)
    exact (V₀.valuation_lt_one_iff _).1 hmem
  have hex : ∃ g ∈ T, φ g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    have hdom : Dominates ξ y := by
      refine ⟨hle, fun f hf => ⟨hle hf.1, ?_⟩⟩
      have hm : (⟨f, hf.1⟩ : y) ∈ maximalIdeal y := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        exact fun h => hf.2 (((ChartProperties.subalgebraSpectrumProperties k).isU_iff _).2 h)
      rw [← hT] at hm
      have hsp : Ideal.span (T : Set y) ≤ RingHom.ker φ := Ideal.span_le.2 (fun g hg => hcon g hg)
      exact (hφ0 f hf.1).1 (hsp hm)
    exact (ChartProperties.normalVarietyProperties k).dom_eq hW hy hξ hξl hdom (FrameOfVariety.dominates_refl ξ)
  obtain ⟨g₀, hg₀T, hg₀⟩ := hex
  obtain ⟨V, hVd, hBV, hTV⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_dvr_of_valuation_lt_one_finset B hFr V₀ hBV₀ (T.image φ) hT0 (φ g₀)
    (Finset.mem_image_of_mem _ hg₀T) hg₀
  obtain ⟨u, hu0, hu1, hum, hua, huz, huV⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_realValuation_of_dvr V
  have hmV : ∀ g : y, g ∈ maximalIdeal y → V.valuation (φ g) < 1 := by
    intro g hg
    rw [← hT] at hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hTV _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [map_zero, map_zero]; exact zero_lt_one
    | add x z _ _ hx hz => rw [map_add]; exact Valuation.map_add_lt _ hx hz
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, map_mul]
      have ha : V.valuation (φ a) ≤ 1 := (V.valuation_le_one_iff _).2 (hBV ⟨a, rfl⟩)
      exact mul_lt_one_of_nonneg_of_lt_one_right ha zero_le hx
  have hB_le : ∀ a : y, u (φ a) ≤ 1 := fun a => (huV _).2 (hBV ⟨a, rfl⟩)
  have ht : ∀ c : k, u (residue ξ (algebraMap k ξ c)) ≤ 1 := fun c => hB_le (algebraMap k y c)
  have hU : ∀ x : ξ, IsUnitIn ξ (x : K) ↔ IsUnit x := fun x => (ChartProperties.subalgebraSpectrumProperties k).isU_iff x
  refine ⟨ptOfResidueValuation ξ u hu0 hu1 hum hua huz ht hU, rfl, hle, fun f hf => ⟨?_, ?_⟩⟩
  · rw [ptOfResidueValuation_v ξ u hu0 hu1 hum hua huz ht hU (hle hf)]; exact hB_le ⟨f, hf⟩
  · rw [ptOfResidueValuation_v ξ u hu0 hu1 hum hua huz ht hU (hle hf)]
    change u (φ ⟨f, hf⟩) < 1 ↔ ¬ IsUnitIn y f
    constructor
    · intro hlt hU
      have hinv : f⁻¹ ∈ y := hU.2.2
      have h1 : u (φ ⟨f, hf⟩) * u (φ ⟨f⁻¹, hinv⟩) = 1 := by
        rw [← hum, ← map_mul]
        have : (⟨f, hf⟩ : y) * ⟨f⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hU.2.1)
        rw [this, map_one, hu1]
      have h2 := hB_le ⟨f⁻¹, hinv⟩
      nlinarith [hu0 (φ ⟨f, hf⟩), hu0 (φ ⟨f⁻¹, hinv⟩)]
    · intro hn
      have hm : (⟨f, hf⟩ : y) ∈ maximalIdeal y := by
        rw [mem_maximalIdeal, mem_nonunits_iff]; exact fun h => hn (((ChartProperties.subalgebraSpectrumProperties k).isU_iff _).2 h)
      have hv := hmV _ hm
      have hzV : φ ⟨f, hf⟩ ∈ V := hBV ⟨_, rfl⟩
      refine lt_of_le_of_ne ((huV _).2 hzV) (fun h1 => ?_)
      have hz0 : φ ⟨f, hf⟩ ≠ 0 := fun h0 => by
        rw [h0, (huz 0).2 rfl] at h1; exact zero_ne_one h1
      have hzi : (φ ⟨f, hf⟩)⁻¹ ∈ V := (huV _).1 (by
        have h3 : u (φ ⟨f, hf⟩) * u (φ ⟨f, hf⟩)⁻¹ = 1 := by rw [← hum, mul_inv_cancel₀ hz0, hu1]
        rw [h1, one_mul] at h3; exact h3.le)
      have hvi := (V.valuation_le_one_iff _).2 hzi
      have h4 : V.valuation (φ ⟨f, hf⟩) * V.valuation (φ ⟨f, hf⟩)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
      exact (mul_lt_one_of_lt_of_le hv hvi).ne h4

end

end Foliation.Curves.GlobalStep

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep

universe u

theorem existsPtWithSupportCentered : ExistsPtWithSupportCentered.{u} := by
  intro k K _ _ _ _ W hW y ξ hy hξ hle
  have := perfectBaseField_of_charZero k
  by_cases h : y = ξ
  · subst h; exact exists_pt_centred_at_support hW hy
  · exact exists_pt_centred_of_lt hW hy hξ hle h

end Foliation.Curves.GlobalStep
