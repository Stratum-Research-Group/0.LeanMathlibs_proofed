import Foliation.AllRanks.Global.FieldCriterion.LastStepListedPiece
import Mathlib.RingTheory.Jacobson.Ring

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_sub_algebraMap_mem_maximal_of_fg [IsAlgClosed k] {A : Subalgebra k L} (hA : A.FG) (m : Ideal A) [hm : m.IsMaximal] (a : A) :
    ∃ c : k, a - algebraMap k A c ∈ m := by
  have : Algebra.FiniteType k A := Subalgebra.fg_iff_finiteType A |>.1 hA
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)).2 (Ideal.Quotient.mk m a)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq, ← hc]
  rfl

theorem isUnitIn_mul_of_isUnitIn {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le_subalgebra {R R' : Subalgebra k L} (h : R ≤ R') {a : L} (ha : IsUnitIn R a) : IsUnitIn R' a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem exists_sub_algebraMap_not_isUnitIn_localizationAt [IsAlgClosed k] {A : Subalgebra k L} (hA : A.FG) (m : Ideal A) [hm : m.IsMaximal]
    {y : L} (hy : y ∈ localizationAt A m) : ∃ c : k, y - algebraMap k L c ∈ localizationAt A m ∧
      ¬ IsUnitIn (localizationAt A m) (y - algebraMap k L c) := by
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨-, hloc⟩ := Localizations.isLocalizationOf_localizationAt hmp
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc y hy
  obtain ⟨ca, hca⟩ := exists_sub_algebraMap_mem_maximal_of_fg hA m ⟨a, ha⟩
  obtain ⟨cb, hcb⟩ := exists_sub_algebraMap_mem_maximal_of_fg hA m ⟨b, hb⟩
  have hbm : (⟨b, hb⟩ : A) ∉ m := (AwaySubalgebras.isUnitIn_localizationAt_iff hmp ⟨b, hb⟩).1 hbU
  have hcb0 : cb ≠ 0 := by
    rintro rfl
    apply hbm
    simpa using hcb
  set c : k := ca / cb with hc

  have hn : (⟨a, ha⟩ : A) - algebraMap k A c * ⟨b, hb⟩ ∈ m := by
    have h1 : (⟨a, ha⟩ : A) - algebraMap k A c * ⟨b, hb⟩ =
        ((⟨a, ha⟩ : A) - algebraMap k A ca) - algebraMap k A c * ((⟨b, hb⟩ : A) - algebraMap k A cb) := by
      have : algebraMap k A c * algebraMap k A cb = algebraMap k A ca := by
        rw [← map_mul, hc, div_mul_cancel₀ _ hcb0]
      rw [mul_sub, this]; ring
    rw [h1]
    exact m.sub_mem hca (m.mul_mem_left _ hcb)
  set n : A := (⟨a, ha⟩ : A) - algebraMap k A c * ⟨b, hb⟩ with hndef
  have hnU : ¬ IsUnitIn (localizationAt A m) (n : L) := fun h => (AwaySubalgebras.isUnitIn_localizationAt_iff hmp n).1 h hn
  have hb0 : b ≠ 0 := hbU.2.1
  have heq : a / b - algebraMap k L c = (n : L) * b⁻¹ := by
    rw [hndef]
    push_cast
    field_simp
  have hnx : (n : L) ∈ localizationAt A m := LogCharts.UnitParts.le_localization A m n.2
  refine ⟨c, by rw [heq]; exact (localizationAt A m).mul_mem hnx hbU.2.2, fun hU => hnU ?_⟩
  have : (n : L) = (a / b - algebraMap k L c) * b := by rw [heq]; field_simp
  rw [this]
  exact isUnitIn_mul_of_isUnitIn hU hbU

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E)

theorem hasClosedPointBelow_of_isNormalVariety [IsAlgClosed k] [Desingularization.PerfectBaseField k] {Y : Model k K} (hY : IsNormalVariety Y) : HasClosedPointBelow K Y := by
  intro R hR
  obtain ⟨A, hA, hRA, hAY⟩ := (ChartProperties.normalVarietyProperties k).pt hY hR
  obtain ⟨hRl, hRA'⟩ := (ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA
  have hp := Localizations.isPrime_comapMaximalIdeal hRA'.1 hRl
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal _ hp.ne_top
  have hxA : localizationAt A m ∈ spec A := ⟨m, hm.isPrime, rfl⟩
  have hxR : localizationAt A m ≤ R := by
    rw [Localizations.eq_localizationAt_comapMaximalIdeal hRl hRA']
    exact LogCharts.FaceProjection.localizationAt_antitone hpm
  refine ⟨localizationAt A m, ⟨hAY hxA, fun R' hR' hle => ?_⟩, hxR⟩
  apply le_antisymm hle
  have hxsp : localizationAt A m ∈ spec R' := ((ChartProperties.normalVarietyProperties k).gen hY hR').2 ⟨hAY hxA, hle⟩
  obtain ⟨-, -, hLx⟩ := (ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hxsp
  have hR'l : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_variety hY hR'
  intro y hy
  obtain ⟨a, ha, s, hs, hsU, rfl⟩ := hLx y hy

  obtain ⟨c, hcx, hcU⟩ := exists_sub_algebraMap_not_isUnitIn_localizationAt hA.1 m hsU.1
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hcU
    simpa using hsU
  have hcK : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc0
  set t : K := s * (algebraMap k K c)⁻¹ with ht
  have hci : (algebraMap k K c)⁻¹ ∈ R' := by
    rw [← map_inv₀]; exact R'.algebraMap_mem _
  have htR : t ∈ R' := R'.mul_mem hs hci
  have h1t : ¬ IsUnitIn R' (1 - t) := by
    intro hU
    apply hcU
    have hU' := isUnitIn_of_le_subalgebra hle hU
    have hcU' : IsUnitIn (localizationAt A m) (-(algebraMap k K c)) :=
      ⟨(localizationAt A m).neg_mem ((localizationAt A m).algebraMap_mem c), neg_ne_zero.2 hcK, by
        rw [inv_neg, ← map_inv₀]; exact (localizationAt A m).neg_mem ((localizationAt A m).algebraMap_mem _)⟩
    have : s - algebraMap k K c = (1 - t) * (-(algebraMap k K c)) := by
      rw [ht]; field_simp; ring
    rw [this]
    exact isUnitIn_mul_of_isUnitIn hU' hcU'
  have htU : IsUnitIn R' t := by
    rcases hR'l t htR with h | h
    · exact h
    · exact absurd h h1t
  have hsU' : IsUnitIn R' s := by
    have : s = t * algebraMap k K c := by rw [ht]; field_simp
    rw [this]
    refine isUnitIn_mul_of_isUnitIn htU ⟨R'.algebraMap_mem c, hcK, ?_⟩
    rw [← map_inv₀]; exact R'.algebraMap_mem _
  rw [div_eq_mul_inv]
  exact R'.mul_mem ha hsU'.2.2

variable (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem lastStepListedPiece_of_isAlgClosed (h0 : FoliationSetting K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π) (hL0a : ListedPieceOfGoodStarCover K F X π)
    (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS)
    (hRF : FieldCriterionHypothesesAt K F X π ff (S.coarseSpace S.length) (resolvedList V La Mb af S)) :
    ResolvedListIsListedPiece K F X π ff V La af Mb S := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hO := (resLast_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE).1
  refine lastStepListedPiece_of_fieldCriterionHypothesesAt K F X π h0 hL2 hL0a ff hD hCP hS hNE (fun R hR => ?_) hRF
  exact hasClosedPointBelow_of_isNormalVariety K (isNormalVariety_of_isFrameOpen K F X π ff hO ⟨R, hR⟩) R hR

end Foliation.AllRanks.Global.FieldCriterion
