import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NormalizedBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion
universe u

theorem reesSpecializationCriterion_of_modelProperties (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k) : ReesSpecializationCriterion k := by
  intro K _ _ _ jj F Ach T J w w' R R' hch hsub hT hne hJ hcos hw hw' hR cR hR' cR'
  have hT' : (T : Set K) ⊆ Ach := fun f hf => hT f hf
  have hopen : IsOpenSubspace (spec Ach) F.X := ⟨hsub, fun R₁ hR₁ => ⟨Ach, hch, hR₁, subset_rfl⟩⟩
  have hidl : IsCoherentIdeal (spec Ach) J := hI.loc fun R₁ hR₁ => ⟨Ach, T, hch, hR₁, ⟨hT', hJ⟩, hne⟩
  have pos : ∀ u ∈ F.tube (spec Ach), 0 < idealNorm (spec Ach) J u := fun u hu =>
    hM.pos (hM.self F).1 hopen hidl hcos hu
  obtain ⟨s, hs, hs0, hRs⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hV hN hch hT' hJ hR
  obtain ⟨s', hs', hs0', hRs'⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hV hN hch hT' hJ hR'
  obtain ⟨hBR, hnR, hAR, hTR⟩ := normalizedBlowupChart_le_and_div_mem_of_mem_spec hB hRs
  obtain ⟨hBR', hnR', hAR', hTR'⟩ := normalizedBlowupChart_le_and_div_mem_of_mem_spec hB hRs'
  have en : idealNorm (spec Ach) J w = w.v s := idealNorm_eq_toFun_of_div_mem hV hP hch hT' hJ hw.2.2 cR hAR hs hs0 hTR
  have en' : idealNorm (spec Ach) J w' = w'.v s' :=
    idealNorm_eq_toFun_of_div_mem hV hP hch hT' hJ hw'.2.2 cR' hAR' hs' hs0' hTR'
  have ps : 0 < w.v s := en ▸ pos w hw
  have ps' : 0 < w'.v s' := en' ▸ pos w' hw'
  have hsw : s ∈ w.R := cR.1 (hAR (hT' hs))
  have hsw' : s' ∈ w.R := cR.1 (hAR (hT' hs'))
  have hs'w' : s' ∈ w'.R := cR'.1 (hAR' (hT' hs'))
  have hu1R : s' / s ∈ R := hTR s' hs'
  have hs'v : w.v s' = w.v (s' / s) * w.v s := by
    conv_lhs => rw [← div_mul_cancel₀ s' hs0]
    exact w.mul _ (cR.1 hu1R) _ hsw
  rw [en, en']
  constructor
  · intro hle d h hA hicl hlt
    have hu1 : IsUnitIn R (s' / s) :=
      isUnitIn_of_inv_mem hu1R (div_ne_zero hs0' hs0) (by rw [inv_div]; exact hle (hTR' s hs))
    have hvs : w.v s' = w.v s := by rw [hs'v, toFun_eq_one_of_isUnitIn cR hu1, one_mul]
    have hsub' : ((Submodule.span Ach (T : Set K) ^ d : Submodule Ach K) : Set K) ⊆
        idealIntegralClosure R' {s' ^ d} := by
      intro x hx
      refine (hIc.span (R := R') (I := {s' ^ d})).2.2.1 (Submodule.mem_span_singleton.2
        ⟨⟨x / s' ^ d, div_pow_mem_of_mem_span_pow hAR' hTR' d x hx⟩, ?_⟩)
      show x / s' ^ d * s' ^ d = x
      exact div_mul_cancel₀ x (pow_ne_zero d hs0')
    have hh : h ∈ spanIn R' {s' ^ d} := by
      rw [← hIc.princ hnR']; exact hIc.mono hAR' hsub' hicl
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hh
    have hr' : (r : K) * s' ^ d = h := hr
    by_cases hu : IsUnitIn R' (r : K)
    · exfalso
      have huR : IsUnitIn R (r : K) := isUnitIn_of_inv_mem (hle r.2) hu.2.1 (hle hu.2.2)
      have : w.v h = w.v s ^ d := by
        rw [← hr', w.mul _ (cR.1 (hle r.2)) _ (pow_mem hsw' d), toFun_pow w hsw' d, toFun_eq_one_of_isUnitIn cR huR,
          one_mul, hvs]
      exact lt_irrefl _ (this ▸ hlt)
    · have hlt' : w'.v r < 1 := (cR'.2 _ r.2).2.2 hu
      rw [← hr', w'.mul _ (cR'.1 r.2) _ (pow_mem hs'w' d), toFun_pow w' hs'w' d]
      exact mul_lt_of_lt_one_left (pow_pos ps' d) hlt'
  · intro H
    have hmem1 : s' ∈ idealIntegralClosure Ach ((Submodule.span Ach (T : Set K) ^ 1 : Submodule Ach K) : Set K) := by
      rw [pow_one]
      exact (hIc.span (R := Ach)
        (I := ((Submodule.span Ach (T : Set K) : Submodule Ach K) : Set K))).2.2.1
        (Submodule.subset_span (Submodule.subset_span hs'))
    have hnlt : ¬ w.v (s' / s) < 1 := by
      intro hl
      have h1 : w.v s' < w.v s ^ 1 := by rw [pow_one, hs'v]; exact mul_lt_of_lt_one_left ps hl
      have h2 := H 1 s' (hT' hs') hmem1 h1
      rw [pow_one] at h2
      exact lt_irrefl _ h2
    have hu1 : IsUnitIn R (s' / s) := isUnitIn_of_isCentredAt_of_not_lt_one cR hu1R hnlt
    have hvs : w.v s' = w.v s := by rw [hs'v, toFun_eq_one_of_isUnitIn cR hu1, one_mul]
    have hss : s / s' ∈ R := by have := hu1.2.2; rwa [inv_div] at this
    have hBR'R : normalizedBlowupChart Ach T s' ≤ R := normalizedBlowupChart_le hB hAR hnR fun t ht => by
      have : t / s' = t / s * (s / s') := by field_simp
      rw [this]; exact mul_mem (hTR t ht) hss
    have hunit : ∀ b ∈ normalizedBlowupChart Ach T s', IsUnitIn R' b → IsUnitIn R b := by
      intro b hb hu
      refine isUnitIn_of_isCentredAt_of_not_lt_one cR (hBR'R hb) fun hlt => ?_
      obtain ⟨E, hE⟩ := exists_mul_pow_mem_idealIntegralClosure_of_isIntegral Ach (T : Set K) hs' hs0' (NormalizedBlowupLocalization.mem_normalization_iff.1 hb)
      have hsubA : ((Submodule.span Ach (T : Set K) ^ E : Submodule Ach K) : Set K) ⊆ Ach :=
        fun x hx => by
          have := div_pow_mem_of_mem_span_pow (le_refl Ach) (s := 1)
            (fun t ht => by rw [div_one]; exact hT' ht) E x hx
          rwa [one_pow, div_one] at this
      have huA : b * s' ^ E ∈ Ach := (hIc.sub hch.2.2 hsubA hE).1
      have hbw : b ∈ w.R := cR.1 (hBR'R hb)
      have hlt2 : w.v (b * s' ^ E) < w.v s ^ E := by
        rw [w.mul _ hbw _ (pow_mem hsw' E), toFun_pow w hsw' E, hvs]
        exact mul_lt_of_lt_one_left (pow_pos ps E) hlt
      have key := H E (b * s' ^ E) huA hE hlt2
      rw [w'.mul _ (cR'.1 (hBR' hb)) _ (pow_mem hs'w' E), toFun_pow w' hs'w' E, toFun_eq_one_of_isUnitIn cR' hu,
        one_mul] at key
      exact lt_irrefl _ key
    intro x hx
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := ((hB.spec_iff.1 hRs').2).2 x hx
    rw [div_eq_mul_inv]
    exact mul_mem (hBR'R ha) (hunit b hb hu).2.2

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
