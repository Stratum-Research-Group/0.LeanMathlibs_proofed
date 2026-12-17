import Foliation.AllRanks.Global.FieldCriterion.CentreDVRFromValuationRingInclusion
import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPrimeOverPoint
import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupOpenOfType
import Foliation.AllRanks.Global.FieldCriterion.DominationAndBlowupLemmas

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem inv_mem_locE_valuationCentre_of_inv_mem (W : ValuationSubring E) (B : Subalgebra k E) (hBW : ∀ x ∈ B, x ∈ W) {x : E}
    (hx : x ∈ Stages.locE B (valuationCentre W B hBW)) (hx0 : x ≠ 0) (hxW : x⁻¹ ∈ W) :
    x⁻¹ ∈ Stages.locE B (valuationCentre W B hBW) := by
  have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨b, s, hs, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hP).1 hx
  have hsW : ((s : E))⁻¹ ∈ W := locE_valuationCentre_le W B hBW _ (InvariantIdeals.inv_mem_localizationAt_of_not_mem s hs)
  have hs0 : (s : E) ≠ 0 := by
    intro h0; apply hs
    have : s = 0 := Subtype.ext h0
    rw [this]; exact Ideal.zero_mem _
  have hb0 : (b : E) ≠ 0 := by intro h0; apply hx0; rw [h0, zero_div]
  have hbinvW : ((b : E))⁻¹ ∈ W := by
    have e : ((b : E))⁻¹ = ((b : E) / s)⁻¹ * (s : E)⁻¹ := by field_simp
    rw [e]; exact mul_mem hxW hsW
  have hbP : b ∉ valuationCentre W B hBW := by
    intro hbP
    have hm : (⟨(b : E), hBW b b.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := Ideal.mem_comap.1 hbP
    apply (IsLocalRing.mem_maximalIdeal _).1 hm
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hbinvW⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩
  rw [inv_div, div_eq_mul_inv]
  exact mul_mem (InvariantIdeals.self_le_localizationAt B _ s.2) (InvariantIdeals.inv_mem_localizationAt_of_not_mem b hbP)

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem reesValuationRingLeLocalizationAtCentre : ReesValuationRingLeLocalizationAtCentre K F X π := by
  intro hS ff V La af Mb hD CS hK hCP S hSo i hi hic hYl U hU hLP A h hAh hEt hgc μ hμ W hW1 hW2 B hB hle hBW
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hP : (valuationCentre W B hBW).IsPrime := Ideal.IsPrime.comap _
  have hBPW := locE_valuationCentre_le W B hBW

  have hcov := ((hSo.2.2.2.2.1).1 S.length le_rfl).2.2.1
  obtain ⟨Rl, hRl, hlies⟩ := etaleChartPrimeLiesOverPoint K (S.coarseSpace S.length) (S.charts S.length) hcov B hB _ hP
  rw [hYl] at hRl
  obtain ⟨R, hRY, j, hj, hj0, A0, hA0, hRlA0, hdom⟩ := hRl
  have hAB : Statement.mapToExtension K A ≤ B := (KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A)).trans hle
  obtain ⟨p, hp, hlA⟩ := exists_liesOver_localizationAt_of_toE_le K hAB hP
  have hRA : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hYv : IsNormalVariety (normalizedBlowup V af) :=
    isNormalVariety_of_isFrameOpen K F X π ff (nbl_isFrameOpen_isFrameList_listOnBlowup K F X π hS ff hD).1 ⟨R, hRY⟩
  have hlR : Stages.LiesOverPoint K B (valuationCentre W B hBW) R := dominates_trans hlies (dominates_toE K hdom)
  have hEq : Desingularization.LogRegularModels.localizationAt A p = R :=
    eq_of_liesOver_of_liesOver K (normalizedBlowup V af) hYv _ (hU.1 (hAh.2.1 hRA)) R hRY B _ hP hlA hlR
  have hRA' : R ∈ spec A := hEq ▸ hRA
  obtain ⟨Sg, -, hSA, -, hSi⟩ := hi A hAh.1 (hAh.2.1.trans hU.1)
  have hRlBP : ∀ y ∈ Rl, ((y : K) : E) ∈ Stages.locE B (valuationCentre W B hBW) := fun y hy => hlies.1 (mem_toE hy)
  have hA0Rl : A0 ≤ Rl := AwaySubalgebras.le_of_mem_spec hRlA0
  have hdivj : ∀ f ∈ i R, f / j ∈ Rl := by
    intro f hf
    apply hA0Rl
    rw [hA0]
    have hmem : f / j ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' i R) :=
      Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' i R))
      (x := ⟨f / j, hmem⟩))
  have hRW : ∀ r ∈ R, ((r : K) : E) ∈ W := fun r hr => hBPW _ (hRlBP r (hdom.1 hr))
  have hjE0 : ((j : K) : E) ≠ 0 := fun h0 => hj0 (by exact_mod_cast h0)

  obtain ⟨-, a, ha, ha0, Q, hQ, -, -, hO⟩ := hμ
  have hIA : ∀ g ∈ InvariantIdeals.sectionsOnPiece K i A, g ∈ frameKummerChart ff A (listOnBlowup V La Mb) h := by
    rintro g ⟨f, hf, -, rfl⟩
    exact KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A) (mem_toE hf)
  have haA : a ∈ frameKummerChart ff A (listOnBlowup V La Mb) h := by
    have hsub : spanIn (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) ⊆
        (frameKummerChart ff A (listOnBlowup V La Mb) h : Set E) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hIA y hy
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul r x _ hx => rw [Subalgebra.smul_def]; exact mul_mem r.2 hx
    exact hsub ha
  have hOW : ∀ x ∈ (Statement.RationalCharts.localizationAt (InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h)
      (InvariantIdeals.sectionsOnPiece K i A) a) Q : Set E), x ∈ W := fun x hx => hW1 x (by rw [hO]; exact hx)
  have hnbl_loc : ∀ x ∈ InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a,
      x ∈ Statement.RationalCharts.localizationAt (InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a) Q :=
    fun x hx => Algebra.subset_adjoin ⟨⟨x, hx⟩, 1, fun h1 => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h1),
      by rw [OneMemClass.coe_one, div_one]⟩
  have hbl_nbl : ∀ x ∈ InvariantIdeals.blowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a,
      x ∈ frameKummerChart ff A (listOnBlowup V La Mb) h → x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h) →
      x ∈ InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a := by
    intro x hx _ hxF
    exact ⟨isIntegral_algebraMap (R := InvariantIdeals.blowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a)
      (x := ⟨x, hx⟩), hxF⟩
  have hgaW : ∀ g ∈ InvariantIdeals.sectionsOnPiece K i A, g / a ∈ W := by
    intro g hg
    have hbl : g / a ∈ InvariantIdeals.blowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a :=
      Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
    have hF : g / a ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h) :=
      div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem _ (hIA g hg)) (InvariantIdeals.mem_fractionFieldIn_of_mem _ haA)
    have hn : g / a ∈ InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a :=
      ⟨isIntegral_algebraMap (R := InvariantIdeals.blowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a)
        (x := ⟨g / a, hbl⟩), hF⟩
    exact hOW _ (hnbl_loc _ hn)

  have hspW : ∀ y ∈ (Submodule.span R Sg : Set K), ((y : K) : E) / a ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      exact hgaW _ ⟨x, hSA hx, fun R' hR' => by rw [hSi R' hR']; exact Submodule.subset_span hx, rfl⟩
    | zero => rw [ZeroMemClass.coe_zero, zero_div]; exact zero_mem _
    | add x y _ _ hx hy =>
      have e : (((x + y : K) : K) : E) / a = ((x : K) : E) / a + ((y : K) : E) / a := by push_cast; ring
      rw [e]; exact add_mem hx hy
    | smul r x _ hx =>
      have e : (((r • x : K) : K) : E) / a = ((r : K) : E) * (((x : K) : E) / a) := by
        rw [Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul]; ring
      rw [e]; exact mul_mem (hRW r r.2) hx
  have hjW : ((j : K) : E) / a ∈ W := by
    have hjR : j ∈ (Submodule.span R Sg : Set K) := by
      have := hSi R hRA'
      rw [this] at hj; exact hj
    exact hspW j hjR

  have hfj : ∀ f : K, f ∈ A → (∀ R' ∈ spec A, f ∈ i R') →
      ((f : K) : E) / ((j : K) : E) ∈ Stages.locE B (valuationCentre W B hBW) := by
    intro f _ hfi
    have h1 := hRlBP _ (hdivj f (hfi R hRA'))
    have e : (((f / j : K) : K) : E) = ((f : K) : E) / ((j : K) : E) := by push_cast; ring
    rw [e] at h1; exact h1
  have hajBP : a / ((j : K) : E) ∈ Stages.locE B (valuationCentre W B hBW) := by
    have hsub : ∀ y ∈ spanIn (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A),
        y / ((j : K) : E) ∈ Stages.locE B (valuationCentre W B hBW) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨f, hf, hfi, rfl⟩ := hy
        exact hfj f hf hfi
      | zero => rw [zero_div]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
      | smul r x _ hx =>
        have e : (r • x) / ((j : K) : E) = (r : E) * (x / ((j : K) : E)) := by
          rw [Subalgebra.smul_def]; simp only [smul_eq_mul]; ring
        rw [e]
        exact mul_mem (InvariantIdeals.self_le_localizationAt B _ (hle r.2)) hx
    exact hsub a ha
  have hjaBP : ((j : K) : E) / a ∈ Stages.locE B (valuationCentre W B hBW) := by
    have := inv_mem_locE_valuationCentre_of_inv_mem W B hBW hajBP (div_ne_zero ha0 hjE0) (by rw [inv_div]; exact hjW)
    rwa [inv_div] at this

  have hgaBP : ∀ g ∈ InvariantIdeals.sectionsOnPiece K i A, g / a ∈ Stages.locE B (valuationCentre W B hBW) := by
    intro g hg
    obtain ⟨f, hf, hfi, rfl⟩ := hg
    have e : ((f : K) : E) / a = (((f : K) : E) / ((j : K) : E)) * (((j : K) : E) / a) := by field_simp
    rw [e]; exact mul_mem (hfj f hf hfi) hjaBP
  have hblBP : InvariantIdeals.blowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a ≤
      Stages.locE B (valuationCentre W B hBW) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact InvariantIdeals.self_le_localizationAt B _ (hle hx)
    · exact hgaBP g hg
  have hK1B : ∀ x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A (listOnBlowup V La Mb) h), x ∈ IntermediateField.adjoin k (B : Set E) :=
    fun x hx => IntermediateField.adjoin.mono k _ _ (fun y hy => hle hy) hx
  have hnblBP : ∀ x ∈ InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a,
      x ∈ Stages.locE B (valuationCentre W B hBW) := fun x hx =>
    mem_locE_of_isIntegral_of_isNormalDomE hB.1 hP (hK1B x hx.2) (KummerCharts.isIntegral_mono_subalgebra hblBP hx.1)
  have hle' : Statement.RationalCharts.localizationAt (InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h) (InvariantIdeals.sectionsOnPiece K i A) a) Q ≤
      Stages.locE B (valuationCentre W B hBW) := by
    apply Algebra.adjoin_le
    rintro z ⟨a', b', hb', rfl⟩
    have hb0 : (b' : E) ≠ 0 := fun h0 => hb' (by
      have : b' = 0 := Subtype.ext h0
      rw [this]; exact Q.zero_mem)
    have hbinv : (b' : E)⁻¹ ∈ Statement.RationalCharts.localizationAt (InvariantIdeals.normalizedBlowupChart (frameKummerChart ff A (listOnBlowup V La Mb) h)
        (InvariantIdeals.sectionsOnPiece K i A) a) Q :=
      Algebra.subset_adjoin ⟨1, b', hb', by rw [OneMemClass.coe_one, one_div]⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hnblBP _ a'.2) (inv_mem_locE_valuationCentre_of_inv_mem W B hBW (hnblBP _ b'.2) hb0 (hOW _ hbinv))
  intro x hx
  rw [hO] at hx
  exact hle' hx

theorem localizationAtCentreIsDVR : LocalizationAtCentreIsDVR K F X π := localizationAtCentreIsDVR_of_reesValuationRingLeLocalizationAtCentre K F X π (reesValuationRingLeLocalizationAtCentre K F X π)

end Foliation.AllRanks.Global.FieldCriterion
