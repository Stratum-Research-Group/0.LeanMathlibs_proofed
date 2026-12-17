import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SncBlowups.EventualPowerMultipliers
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizedBlowupCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mem_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {X : Set K} {x : K}
    (hx : x ∈ Desingularization.LogRegularModels.spanIn R X) : x ∈ Desingularization.LogRegularModels.spanIn R' X := by
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have := Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R') hx
    exact this

lemma div_mem_of_mem_spanIn {O R : Subalgebra k K} (hOR : O ≤ R) {X : Set K} {j : K} (hX : ∀ f ∈ X, f / j ∈ R)
    {p : K} (hp : p ∈ Desingularization.LogRegularModels.spanIn O X) : p / j ∈ R := by
  unfold Desingularization.LogRegularModels.spanIn at hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact R.add_mem hx hy
  | smul r x _ hx =>
    show ((r : K) * x) / j ∈ R
    rw [mul_div_assoc]; exact R.mul_mem (hOR r.2) hx

theorem specBlowupChartMemNormalizedChart_of_integralClosure (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k := by
  intro K _ _ O A T S c j d s hOA hSfin hSA hd hcO hN hPO hprinc hjP hj0 hT
  set Ic := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan A S d with hIc
  set P := Desingularization.LogRegularModels.spanIn O (Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d) with hP
  set B := Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' P) with hBdef
  obtain ⟨hTloc, hTof⟩ := hB.spec_iff.mp hT
  have hBT : B ≤ T := hTof.1
  have hPT : ∀ p ∈ P, p / j ∈ T := fun p hp => hBT (Algebra.subset_adjoin (Or.inr ⟨p, hp, rfl⟩))
  have hprodP : ∀ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d, f ∈ P := fun f hf => Submodule.subset_span hf
  have hAIc : ∀ α ∈ A, ∀ h ∈ Ic, α * h ∈ Ic := fun α hα h hh => by
    rw [hIc, Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.integralClosurePowSpan, ← hI.span.1]
    exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span hh)
  have hAP : ∀ α ∈ A, ∀ p ∈ P, α * p ∈ P := by
    intro α hα p hp
    rw [hP] at hp ⊢
    unfold Desingularization.LogRegularModels.spanIn at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x', hx', h, hh, rfl⟩ := hx
      exact Submodule.subset_span ⟨x', hx', α * h, hAIc α hα h hh, by ring⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  have hAT : A ≤ T := fun α hα => by
    have := hPT _ (hAP α hα j hjP)
    rwa [mul_div_assoc, div_self hj0, mul_one] at this
  have hLeTarget : O ≤ T := le_trans hOA hAT
  have hSd : ∀ a ∈ S, a ^ d ∈ Ic := fun a ha =>
    hI.span.2.2.1 (Submodule.subset_span (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.pow_mem_span_pow (A := A) ha d))
  have hex : ∃ a ∈ S, a ≠ 0 ∧ ∃ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), x ≠ 0 ∧
      j / (x * a ^ d) ∈ T := by
    obtain ⟨F, hFsub, hjF⟩ := Submodule.mem_span_finite_of_mem_span hjP
    obtain ⟨V, hV, hVT⟩ := hB.val_ex hTloc
    have hAV : A ≤ V := le_trans hAT hVT.1
    have hOV : O ≤ V := le_trans hOA hAV
    have hFn : (F : Set K).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Submodule.span_empty] at hjF
      exact hj0 ((Submodule.mem_bot _).mp hjF)
    obtain ⟨f0, hf0F, hspF⟩ := (hB.val hV).2.2 (F : Set K) F.finite_toSet hFn
    have hjV : j ∈ Desingularization.LogRegularModels.spanIn V {f0} := hspF ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizedBlowupCharts.mem_spanIn_of_le hOV hjF
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hjV
    have hyj : j = (y : K) * f0 := by rw [← hy, Subalgebra.smul_def, smul_eq_mul]
    obtain ⟨x, hx, h, hh, hf0⟩ := hFsub hf0F
    have hhV := (hI.val.mp hh) V hV hAV
    rcases S.eq_empty_or_nonempty with hSe | hSn
    · exfalso
      obtain ⟨y', -, hy'⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.exists_eq_pow_mul_of_mem_spanIn_span_pow (b := 0) hAV
        (fun s hs => by rw [hSe] at hs; exact hs.elim) d hhV
      rw [zero_pow hd.ne', zero_mul] at hy'
      apply hj0; rw [hyj, hf0, hy', mul_zero, mul_zero]
    · obtain ⟨g0, hg0S, hsp⟩ := (hB.val hV).2.2 S hSfin hSn
      have hS' : ∀ z ∈ S, ∃ y ∈ V, z = g0 * y := fun z hz => by
        have h1 : z ∈ Desingularization.LogRegularModels.spanIn V {g0} := hsp ▸ Submodule.subset_span hz
        obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp h1
        exact ⟨y, y.2, by rw [← hy, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
      obtain ⟨y', hy'V, hy'⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.exists_eq_pow_mul_of_mem_spanIn_span_pow hAV hS' d hhV
      have hjeq : j = (x * g0 ^ d) * ((y : K) * y') := by rw [hyj, hf0, hy']; ring
      have hq0 : x * g0 ^ d ≠ 0 := by
        intro h0; apply hj0; rw [hjeq, h0, zero_mul]
      have hx0 : x ≠ 0 := left_ne_zero_of_mul hq0
      have hg0 : g0 ≠ 0 := fun h0 => hq0 (by rw [h0, zero_pow hd.ne', mul_zero])
      refine ⟨g0, hg0S, hg0, x, hx, hx0, ?_⟩
      have hqP : x * g0 ^ d ∈ P := hprodP _ ⟨x, hx, g0 ^ d, hSd g0 hg0S, rfl⟩
      have hqT := hPT _ hqP
      have hinv : (x * g0 ^ d / j)⁻¹ = j / (x * g0 ^ d) := inv_div _ _
      by_contra hnot
      have hnu : x * g0 ^ d / j ∈ Desingularization.LogRegularModels.nonUnits T := ⟨hqT, fun hu => hnot (hinv ▸ hu.2.2)⟩
      have hnuV := hVT.2 hnu
      apply hnuV.2
      refine ⟨hVT.1 hqT, div_ne_zero hq0 hj0, ?_⟩
      rw [hinv, hjeq, mul_div_cancel_left₀ _ hq0]
      exact V.mul_mem y.2 hy'V
  obtain ⟨a, ha, ha0, x, hx, hx0, hvT⟩ := hex
  have hCdef := hN a ha ha0
  have hAC : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a := by
    rw [hCdef]; exact fun α hα => Algebra.subset_adjoin (Or.inl hα)
  have hIcC : ∀ h ∈ Ic, h / a ^ d ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a := fun h hh => by
    rw [hCdef]; exact Algebra.subset_adjoin (Or.inr ⟨h, hh, rfl⟩)
  have hChartLe : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a ≤ T := by
    rw [hCdef]
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨h, hh, rfl⟩)
    · exact hAT hz
    · have h1 := hPT _ (hprodP _ ⟨x, hx, h, hh, rfl⟩)
      have := T.mul_mem h1 hvT
      show h / a ^ d ∈ T
      convert this using 1
      field_simp
  obtain ⟨T', ⟨hT'C, hdom⟩, -⟩ := hB.centre hTloc hChartLe
  have hCT' : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a ≤ T' := (hB.spec_iff.mp hT'C).2.1
  have hOT' : O ≤ T' := le_trans hOA (le_trans hAC hCT')
  obtain ⟨g, hgc, hg0, hgsp⟩ := hprinc a ha ha0 T' hT'C
  have hc' : ∀ z ∈ c, ∃ y ∈ T', z = g * y := fun z hz => by
    have h1 : z ∈ Desingularization.LogRegularModels.spanIn T' {g} := hgsp ▸ Submodule.subset_span hz
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp h1
    exact ⟨y, y.2, by rw [← hy, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  set j' := g ^ s * a ^ d with hj'
  have hj'0 : j' ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ ha0)
  have hprodT' : ∀ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.powSpanMulIntegralClosure O A c S s d, f / j' ∈ T' := by
    rintro f ⟨x', hx', h, hh, rfl⟩
    obtain ⟨y, hyT', hy⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.exists_eq_pow_mul_of_mem_spanIn_span_pow hOT' hc' s (Submodule.subset_span hx')
    have := T'.mul_mem hyT' (hCT' (hIcC h hh))
    convert this using 1
    rw [hy, hj']; field_simp
  have hPT' : ∀ p ∈ P, p / j' ∈ T' := fun p hp => Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizedBlowupCharts.div_mem_of_mem_spanIn hOT' hprodT' hp
  have hj'P : j' ∈ P := hprodP _ ⟨g ^ s, Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedBlowupChartEqAdjoinPow.pow_mem_span_pow (A := O) hgc s, a ^ d, hSd a ha, rfl⟩
  have hj'jT : j' / j ∈ T := hPT _ hj'P
  have hjj'T' : j / j' ∈ T' := hPT' _ hjP
  have hj'jT' : j' / j ∈ T' := by
    by_contra hnot
    have hnu : j / j' ∈ Desingularization.LogRegularModels.nonUnits T' := ⟨hjj'T', fun hu => hnot (by rw [← inv_div]; exact hu.2.2)⟩
    have hnuT := hdom.2 hnu
    apply hnuT.2
    exact ⟨hdom.1 hjj'T', div_ne_zero hj0 hj'0, by rw [inv_div]; exact hj'jT⟩
  have hBT' : B ≤ T' := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨p, hp, rfl⟩)
    · exact hOT' hz
    · have := T'.mul_mem (hPT' p hp) hj'jT'
      show p / j ∈ T'
      convert this using 1
      field_simp
  have hTT' : T ≤ T' := by
    intro z hz
    obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hTof.2 z hz
    have hqT' : q ∈ T' := hBT' hq
    have hqU' : Desingularization.LogRegularModels.IsUnitIn T' q := by
      by_contra hnot
      exact (hdom.2 ⟨hqT', hnot⟩).2 hqU
    rw [div_eq_mul_inv]
    exact T'.mul_mem (hBT' hp) hqU'.2.2
  have hTeq : T = T' := le_antisymm hTT' hdom.1
  exact ⟨a, ha, ha0, hTeq ▸ hT'C⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizedBlowupCharts

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
universe u

theorem specBlowupChartMemNormalizedChart (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.SpecBlowupChartMemNormalizedChart k :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizedBlowupCharts.specBlowupChartMemNormalizedChart_of_integralClosure (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k)

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups
