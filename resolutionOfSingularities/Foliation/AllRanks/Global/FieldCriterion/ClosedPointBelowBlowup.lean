import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPointInputs
import Foliation.AllRanks.Global.FieldCriterion.BlowupChainFacts
import Mathlib.RingTheory.Jacobson.Ring
import Foliation.Compat.Algebra.FaceGeneralization
import Foliation.Compat.Algebra.GaussNormValuationBound

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

universe u

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_algebraMap_sub_mem_maximal_of_fg [IsAlgClosed k] {A : Subalgebra k L} (hA : A.FG) (m : Ideal A) [hm : m.IsMaximal] (a : A) :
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

theorem isUnitIn_mul_of_isUnitIn_of_isUnitIn {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le_subalgebra' {R R' : Subalgebra k L} (h : R ≤ R') {a : L} (ha : IsUnitIn R a) : IsUnitIn R' a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem exists_scalar_sub_not_isUnitIn_localizationAt [IsAlgClosed k] {A : Subalgebra k L} (hA : A.FG) (m : Ideal A) [hm : m.IsMaximal]
    {y : L} (hy : y ∈ localizationAt A m) : ∃ c : k, y - algebraMap k L c ∈ localizationAt A m ∧
      ¬ IsUnitIn (localizationAt A m) (y - algebraMap k L c) := by
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨-, hloc⟩ := Localizations.isLocalizationOf_localizationAt hmp
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc y hy
  obtain ⟨ca, hca⟩ := exists_algebraMap_sub_mem_maximal_of_fg hA m ⟨a, ha⟩
  obtain ⟨cb, hcb⟩ := exists_algebraMap_sub_mem_maximal_of_fg hA m ⟨b, hb⟩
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
  exact isUnitIn_mul_of_isUnitIn_of_isUnitIn hU hbU

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_of_residue_trivial_of_isLocalSubalgebra {K : IntermediateField k E} {y R : Subalgebra k K} (hRl : IsLocalSubalgebra R)
    (hLx : ∀ z ∈ y, ∃ a ∈ R, ∃ s ∈ R, IsUnitIn y s ∧ z = a / s)
    (hres : ∀ s ∈ y, ∃ c : k, s - algebraMap k K c ∈ y ∧ ¬ IsUnitIn y (s - algebraMap k K c))
    (hle : R ≤ y) : y ≤ R := by
  intro z hz
  obtain ⟨a, ha, s, hs, hsU, rfl⟩ := hLx z hz
  obtain ⟨c, -, hcU⟩ := hres s hsU.1
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hcU
    simpa using hsU
  have hcK : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc0
  set t : K := s * (algebraMap k K c)⁻¹ with ht
  have hci : (algebraMap k K c)⁻¹ ∈ R := by
    rw [← map_inv₀]; exact R.algebraMap_mem _
  have htR : t ∈ R := R.mul_mem hs hci
  have h1t : ¬ IsUnitIn R (1 - t) := by
    intro hU
    apply hcU
    have hU' := isUnitIn_of_le_subalgebra' hle hU
    have hcU' : IsUnitIn y (-(algebraMap k K c)) :=
      ⟨y.neg_mem (y.algebraMap_mem c), neg_ne_zero.2 hcK, by
        rw [inv_neg, ← map_inv₀]; exact y.neg_mem (y.algebraMap_mem _)⟩
    have : s - algebraMap k K c = (1 - t) * (-(algebraMap k K c)) := by
      rw [ht]; field_simp; ring
    rw [this]
    exact isUnitIn_mul_of_isUnitIn_of_isUnitIn hU' hcU'
  have htU : IsUnitIn R t := by
    rcases hRl t htR with h | h
    · exact h
    · exact absurd h h1t
  have hsU' : IsUnitIn R s := by
    have : s = t * algebraMap k K c := by rw [ht]; field_simp
    rw [this]
    refine isUnitIn_mul_of_isUnitIn_of_isUnitIn htU ⟨R.algebraMap_mem c, hcK, ?_⟩
    rw [← map_inv₀]; exact R.algebraMap_mem _
  rw [div_eq_mul_inv]
  exact R.mul_mem ha hsU'.2.2

theorem pointBelowClosedPointIsClosed [IsAlgClosed k] [Desingularization.PerfectBaseField k] (K : IntermediateField k E) (X : Model k K)
    (π : IdealSheaf k K) : PointBelowClosedPointIsClosed K X π := by
  intro hX Y c hYm hc y' y hy' hyY hdom
  obtain ⟨W, hWm, hYW⟩ := hYm
  have hYv : IsNormalVariety Y := isNormalVariety_of_openIn_model hX hWm hYW ⟨y, hyY⟩
  have hNv : IsNormalVariety (normalizedBlowup Y c) := ((ChartProperties.normalizedBlowupChartDescription k).var hYv hc).1
  obtain ⟨A, hA, hy'A, hAN⟩ := (ChartProperties.normalVarietyProperties k).pt hNv hy'.1
  obtain ⟨hy'l, hy'A'⟩ := (ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hy'A
  have hp := Localizations.isPrime_comapMaximalIdeal hy'A'.1 hy'l
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal _ hp.ne_top
  have hxA : localizationAt A m ∈ spec A := ⟨m, hm.isPrime, rfl⟩
  have hxy' : localizationAt A m ≤ y' := by
    rw [Localizations.eq_localizationAt_comapMaximalIdeal hy'l hy'A']
    exact LogCharts.FaceProjection.localizationAt_antitone hpm
  have hx_eq : localizationAt A m = y' := hy'.2 _ (hAN hxA) hxy'
  have hres : ∀ s ∈ y, ∃ c : k, s - algebraMap k K c ∈ y ∧ ¬ IsUnitIn y (s - algebraMap k K c) := by
    intro s hs
    have hs' : s ∈ localizationAt A m := by rw [hx_eq]; exact hdom.1 hs
    obtain ⟨c, -, hcU⟩ := exists_scalar_sub_not_isUnitIn_localizationAt hA.1 m hs'
    refine ⟨c, y.sub_mem hs (y.algebraMap_mem c), fun hU => hcU ?_⟩
    rw [hx_eq]; exact isUnitIn_of_le_subalgebra' hdom.1 hU
  refine ⟨hyY, fun R hR hle => ?_⟩
  apply le_antisymm hle
  have hysp : y ∈ spec R := ((ChartProperties.normalVarietyProperties k).gen hYv hR).2 ⟨hyY, hle⟩
  obtain ⟨-, -, hLx⟩ := (ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hysp
  exact le_of_residue_trivial_of_isLocalSubalgebra (isLocalSubalgebra_of_mem_variety hYv hR) hLx hres hle

theorem pointBelowClosedPointIsClosed_of_charZero [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (X : Model k K)
    (π : IdealSheaf k K) : PointBelowClosedPointIsClosed K X π := by
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  exact pointBelowClosedPointIsClosed K X π

end Foliation.AllRanks.Global.FieldCriterion

end
