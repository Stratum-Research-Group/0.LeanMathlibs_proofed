import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupChartDivPow
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem div_pow_mem_valuationSubalgebra_of_mem_integralClosure {R O : Subalgebra k K} {S : Set K} {s m : K} {e : ℕ} (hO : IsValuationSubalgebra O) (hR : R ≤ O)
    (hS : ∀ f ∈ S, f / s ∈ O) (hm : m ∈ idealIntegralClosure R (((Submodule.span R S) ^ e : Submodule R K) : Set K)) :
    m / s ^ e ∈ O := by
  have hm' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms.mem_spanIn_of_mem_idealIntegralClosure hm hO hR
  have key : ∀ y ∈ Submodule.span O (((Submodule.span R S) ^ e : Submodule R K) : Set K), y / s ^ e ∈ O := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact div_pow_mem_of_mem_span_pow hR hS e x hx
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul a x _ hx =>
      show (a : K) * x / s ^ e ∈ O
      rw [mul_div_assoc]; exact O.mul_mem a.2 hx
  exact key m hm'

theorem exists_uniform_bound_of_finite {α : Type u} {T : Set α} (hT : T.Finite) {P : α → ℕ → Prop} (h : ∀ t ∈ T, ∃ e, P t e) :
    ∃ e₀ : ℕ, ∀ t ∈ T, ∃ e ≤ e₀, P t e := by
  choose! f hf using h
  obtain ⟨e₀, he₀⟩ := (hT.image f).bddAbove
  exact ⟨e₀, fun t ht => ⟨f t, he₀ ⟨t, ht, rfl⟩, hf t ht⟩⟩

theorem blowupChart_integralClosure_pow_le_normalization (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {R : Subalgebra k K} {S : Set K} {s : K} {d : ℕ} :
    blowupChart R (idealIntegralClosure R (((Submodule.span R S) ^ d : Submodule R K) : Set K)) (s ^ d) ≤
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart R S s) := by
  refine Algebra.adjoin_le (Set.union_subset (fun r hr => ?_) ?_)
  · have hr' : r ∈ blowupChart R S s := Algebra.subset_adjoin (Or.inl hr)
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationLocalization.mem_normalization_iff_isIntegral.2
      (isIntegral_algebraMap (R := blowupChart R S s) (A := K) (x := (⟨r, hr'⟩ : blowupChart R S s)))
  · rintro _ ⟨b, hb, rfl⟩
    exact div_pow_mem_normalization_blowupChart hB hb

theorem normalization_le_blowupChart_integralClosure_pow (hIc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms k) {A R : Subalgebra k K} (hl : IsLocalizationOf A R) {S : Set K} {s : K}
    (s0 : s ≠ 0) (hs : s ∈ S) {T : Set K}
    (hT : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart A S s) : Set K) = spanIn (blowupChart A S s) T) {d : ℕ} (hd : 0 < d)
    (hTd : ∀ t ∈ T, ∃ e ≤ d, t * s ^ e ∈ idealIntegralClosure A (((Submodule.span A S) ^ e : Submodule A K) : Set K)) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart R S s) ≤
      blowupChart R (idealIntegralClosure R (((Submodule.span R S) ^ d : Submodule R K) : Set K)) (s ^ d) := by
  set M := idealIntegralClosure R (((Submodule.span R S) ^ d : Submodule R K) : Set K) with hMdef
  set C := blowupChart R M (s ^ d) with hCdef
  have hsd : s ^ d ≠ 0 := pow_ne_zero _ s0
  have hsQ : s ∈ Submodule.span R S := Submodule.subset_span hs
  have hRC : ∀ r ∈ R, r ∈ C := fun r hr => Algebra.subset_adjoin (Or.inl hr)
  have hMC : ∀ b ∈ M, b / s ^ d ∈ C := fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hQM : ∀ b ∈ ((Submodule.span R S) ^ d : Submodule R K), b ∈ M :=
    fun b hb => (hIc.span (R := R)).2.2.1 (Submodule.subset_span hb)
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hfs : ∀ f ∈ S, f / s ∈ C := by
    intro f hf
    have e : f * s ^ d' / s ^ (d' + 1) = f / s := by
      rw [pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ s0)]
    have hm : f * s ^ d' ∈ ((Submodule.span R S) ^ (d' + 1) : Submodule R K) := by
      rw [pow_succ']
      exact Submodule.mul_mem_mul (Submodule.subset_span hf) (Submodule.pow_mem_pow _ hsQ d')
    rw [← e]; exact hMC _ (hQM _ hm)
  have hDC : blowupChart A S s ≤ C :=
    Algebra.adjoin_le (Set.union_subset (fun a ha => hRC a (hl.1 ha)) (by rintro _ ⟨f, hf, rfl⟩; exact hfs f hf))
  have hTC : ∀ t ∈ T, t ∈ C := by
    intro t htT
    obtain ⟨e, he, ht⟩ := hTd t htT
    have hb := idealIntegralClosure_span_pow_subset_of_le hIc hl.1 S e ht
    have hb2 := mul_mem_idealIntegralClosure_span_pow_add hIc hb (Submodule.pow_mem_pow _ hsQ (d' + 1 - e))
    rw [Nat.add_sub_cancel' he] at hb2
    have et : t * s ^ e * s ^ (d' + 1 - e) / s ^ (d' + 1) = t := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' he, mul_div_cancel_right₀ _ hsd]
    rw [← et]; exact hMC _ hb2
  have hspan : ∀ y ∈ spanIn (blowupChart A S s) T, y ∈ C := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hTC x hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      show (a : K) * x ∈ C
      exact C.mul_mem (hDC a.2) hx
  have hDE : blowupChart A S s ≤ blowupChart R S s :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (fun a ha => hl.1 ha))
  intro x hx
  obtain ⟨δ, ⟨hδA, hδu⟩, hδx⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.exists_mul_mem_normalization_of_exists_mul_mem hDE (fun δ => δ ∈ A ∧ IsUnitIn R δ)
    ⟨A.one_mem, isUnitIn_one⟩ (fun a b ha hb => ⟨A.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩)
    (fun a ha => Algebra.subset_adjoin (Or.inl ha.1)) (fun y hy => exists_unit_mul_mem_blowupChart_of_isLocalizationOf hl S s hy) x hx
  have hδC : δ * x ∈ C := by
    apply hspan; rw [← hT]; exact hδx
  have e : x = δ⁻¹ * (δ * x) := by rw [← mul_assoc, inv_mul_cancel₀ hδu.2.1, one_mul]
  rw [e]; exact C.mul_mem (hRC _ hδu.2.2) hδC

theorem exists_spanIn_normalization_blowupChart_bounded (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {S : Set K} (hSf : S.Finite)
    {s : K} (hs : s ∈ S) (s0 : s ≠ 0) :
    ∃ T : Set K, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart A S s) : Set K) = spanIn (blowupChart A S s) T ∧
      ∃ e₀ : ℕ, ∀ t ∈ T, ∃ e ≤ e₀, t * s ^ e ∈ idealIntegralClosure A (((Submodule.span A S) ^ e : Submodule A K) : Set K) := by
  have hle : A ≤ blowupChart A S s := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  obtain ⟨-, T, hTf, hT⟩ := hNF (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.fg_adjoin_union_image_div s hA.1 hSf) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties.isFractionField_mono hle hA.2.1)
  refine ⟨T, hT, exists_uniform_bound_of_finite hTf fun t ht => ?_⟩
  have htn : t ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart A S s) := by
    show t ∈ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart A S s) : Set K); rw [hT]; exact Submodule.subset_span ht
  exact exists_mul_pow_mem_integralClosure_of_isIntegral hs s0 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationLocalization.mem_normalization_iff_isIntegral.1 htn)

def NormalizationFinitenessBound (A : Subalgebra k K) (S : Set K) (s : K) (E : ℕ) : Prop :=
  ∃ T : Set K, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart A S s) : Set K) = spanIn (blowupChart A S s) T ∧
    ∀ t ∈ T, ∃ e ≤ E, t * s ^ e ∈ idealIntegralClosure A (((Submodule.span A S) ^ e : Submodule A K) : Set K)

theorem NormalizationFinitenessBound.mono {A : Subalgebra k K} {S : Set K} {s : K} {E E' : ℕ} (h : NormalizationFinitenessBound A S s E) (hE : E ≤ E') :
    NormalizationFinitenessBound A S s E' := by
  obtain ⟨T, hT, hTd⟩ := h
  exact ⟨T, hT, fun t ht => by obtain ⟨e, he, h⟩ := hTd t ht; exact ⟨e, he.trans hE, h⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem normalizedBlowupEqBlowupIntegralClosurePow (_hI : IntegralClosurePowCoherent.{u} p) : NormalizedBlowupEqBlowupIntegralClosurePow.{u} p := by
  intro K _ _ H hH _hQP j₀ hj₀
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms.{u} p
  have hIc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.integralClosureAxioms.{u} p
  have hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties.{u} p
  have hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart.{u} p
  obtain ⟨s₀, hs₀f, -, hs₀c, hHeq⟩ := hH.1
  have hgen : ∀ A ∈ s₀, ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ spec A, j₀ R = spanIn R S :=
    fun A hA => hj₀ A (hs₀c A hA) (by rw [hHeq]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA)
  choose! Sg hSg using hgen
  have h1 : ∀ A ∈ s₀, ∃ E : ℕ, ∀ s ∈ Sg A, s ≠ 0 → NormalizationFinitenessBound A (Sg A) s E := by
    intro A hA
    obtain ⟨E, hE⟩ := exists_uniform_bound_of_finite (hSg A hA).1 (P := fun s E => s ≠ 0 → NormalizationFinitenessBound A (Sg A) s E)
      (fun s hs => by
        by_cases s0 : s = 0
        · exact ⟨0, fun h => absurd s0 h⟩
        · obtain ⟨T, hT, e₀, he₀⟩ := exists_spanIn_normalization_blowupChart_bounded hNF (hs₀c A hA) (hSg A hA).1 hs s0
          exact ⟨e₀, fun _ => ⟨T, hT, he₀⟩⟩)
    refine ⟨E, fun s hs s0 => ?_⟩
    obtain ⟨E', hE', hP⟩ := hE s hs
    exact (hP s0).mono hE'
  obtain ⟨E, hE⟩ := exists_uniform_bound_of_finite hs₀f (P := fun A E => ∀ s ∈ Sg A, s ≠ 0 → NormalizationFinitenessBound A (Sg A) s E) h1
  refine ⟨E + 1, Nat.succ_pos _, ?_⟩
  set d := E + 1 with hd
  have hKEY : ∀ A ∈ s₀, ∀ R ∈ spec A, ∀ s ∈ Sg A, s ≠ 0 →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart R (Sg A) s) =
        blowupChart R (idealIntegralClosure R (((Submodule.span R (Sg A)) ^ d : Submodule R K) : Set K)) (s ^ d) := by
    intro A hA R hR s hs s0
    obtain ⟨E', hE', hP⟩ := hE A hA
    obtain ⟨T, hT, hTd⟩ := (hP s hs s0).mono (hE'.trans (Nat.le_succ E))
    exact le_antisymm (normalization_le_blowupChart_integralClosure_pow hIc (hB.spec_iff.1 hR).2 s0 hs hT (Nat.succ_pos _) hTd) (blowupChart_integralClosure_pow_le_normalization hB)
  have hJ : ∀ A ∈ s₀, ∀ R ∈ spec A,
      idealIntegralClosure R (spanIn R ((Submodule.span R (j₀ R) ^ d : Submodule R K) : Set K)) =
        idealIntegralClosure R (((Submodule.span R (Sg A)) ^ d : Submodule R K) : Set K) := by
    intro A hA R hR
    rw [(hSg A hA).2.2.2 R hR]
    simp only [spanIn, Submodule.span_eq]
  ext R'
  constructor
  · rintro ⟨R, hRH, m, hm, hm0, hR'spec, hdom⟩
    have hRH' := hRH
    rw [hHeq] at hRH'
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRH'
    obtain ⟨hSf, -, ⟨f₀, hf₀S, hf₀⟩, hjS⟩ := hSg A hA
    beta_reduce at hm hR'spec
    rw [hJ A hA R hRA] at hm hR'spec
    set S := Sg A with hSdef
    set M := idealIntegralClosure R (((Submodule.span R S) ^ d : Submodule R K) : Set K) with hMdef
    have hR'loc := (hB.spec_iff.1 hR'spec).1
    have hCR' := (hB.spec_iff.1 hR'spec).2.1
    obtain ⟨O, hO, hOd⟩ := hB.val_ex hR'loc
    obtain ⟨g, hgS, hg⟩ := (hB.val hO).2.2 S hSf ⟨f₀, hf₀S⟩
    have hRO : R ≤ O := hdom.1.trans hOd.1
    have g0 : g ≠ 0 := by
      rintro rfl
      have h0 : f₀ ∈ spanIn O S := Submodule.subset_span hf₀S
      rw [hg] at h0
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h0
      rw [smul_zero] at ha
      exact hf₀ ha.symm
    have hSg' : ∀ f ∈ S, f / g ∈ O := fun f hf => by
      have hy : f ∈ spanIn O S := Submodule.subset_span hf
      rw [hg] at hy
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy
      rw [← ha]
      show (a : K) * g / g ∈ O
      rw [mul_div_cancel_right₀ _ g0]; exact a.2
    have hmO : m / g ^ d ∈ O := div_pow_mem_valuationSubalgebra_of_mem_integralClosure hO hRO hSg' hm
    have hgd0 : g ^ d ≠ 0 := pow_ne_zero _ g0
    have hgM : g ^ d ∈ M := (hIc.span (R := R)).2.2.1
      (Submodule.subset_span (Submodule.pow_mem_pow _ (Submodule.subset_span hgS) d))
    have hu : g ^ d / m ∈ R' := hCR' (Algebra.subset_adjoin (Or.inr ⟨g ^ d, hgM, rfl⟩))
    have hUu : IsUnitIn R' (g ^ d / m) := by
      by_contra hn
      have h1 : g ^ d / m ∈ nonUnitsIn O := hOd.2 ⟨hu, hn⟩
      exact h1.2 ⟨hOd.1 hu, div_ne_zero hgd0 hm0, by rw [inv_div]; exact hmO⟩
    have hv : IsUnitIn R' (m / g ^ d) :=
      ⟨by rw [← inv_div]; exact hUu.2.2, div_ne_zero hm0 hgd0, by rw [inv_div]; exact hu⟩
    have hC₂ : blowupChart R M (g ^ d) ≤ R' := by
      refine Algebra.adjoin_le (Set.union_subset (fun r hr => hCR' (Algebra.subset_adjoin (Or.inl hr))) ?_)
      rintro _ ⟨b, hb, rfl⟩
      have e : b / g ^ d = b / m * (m / g ^ d) := (div_mul_div_cancel₀ hm0).symm
      show b / g ^ d ∈ R'
      rw [e]; exact R'.mul_mem (hCR' (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))) hv.1
    have hsw := mem_spec_of_mem_spec_of_isUnitIn hB hv (Algebra.subset_adjoin (Or.inr ⟨m, hm, rfl⟩)) hC₂
      (fun y hy => exists_mul_div_pow_mem_blowupChart hm0 hm hy) hR'spec
    have hsw' : R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart R S g)) := by
      rw [hKEY A hA R hRA g hgS g0]; exact hsw
    exact ((hN.at_pt hH hj₀ hRH (hjS R hRA)).2 ⟨g, hgS, g0, hsw'⟩).1
  · intro hR'
    obtain ⟨R, hRH, -, -, -, -, -, -, hdom⟩ := id hR'
    have hRH' := hRH
    rw [hHeq] at hRH'
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRH'
    obtain ⟨s, hsS, s0, hs⟩ := (hN.at_pt hH hj₀ hRH ((hSg A hA).2.2.2 R hRA)).1 ⟨hR', hdom.1⟩
    have hs' : R' ∈ spec (blowupChart R (idealIntegralClosure R (((Submodule.span R (Sg A)) ^ d : Submodule R K) : Set K)) (s ^ d)) := by
      rw [← hKEY A hA R hRA s hsS s0]; exact hs
    refine ⟨R, hRH, s ^ d, ?_, pow_ne_zero _ s0, ?_, hdom⟩
    · beta_reduce
      rw [hJ A hA R hRA]
      exact (hIc.span (R := R)).2.2.1
        (Submodule.subset_span (Submodule.pow_mem_pow _ (Submodule.subset_span hsS) d))
    · beta_reduce
      rw [hJ A hA R hRA]
      exact hs'

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
