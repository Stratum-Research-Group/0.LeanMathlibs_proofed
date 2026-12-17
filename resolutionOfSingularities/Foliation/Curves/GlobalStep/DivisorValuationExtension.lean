import Foliation.Curves.GlobalStep.CentreOfExtendedValuation
import Foliation.Curves.GlobalStep.DivisorValuationStatement
import Foliation.Curves.GlobalStep.PowersOfIteratedDerivatives

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem divisorValuationExtendsToChart : DivisorValuationExtendsToChart.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV c hc L _ _ _ _ ch E hE hEV hAE ν hν
  have hIP : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hgint : ∀ x ∈ insert ch.g (Set.range ch.t), IsIntegral K x := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow]; exact isIntegral_algebraMap)
  have hA'c : IsAffineChart ch.A' := isChart_integralClosure_of_finite ch.A ch.isChart (insert ch.g (Set.range ch.t))
    ((Set.finite_range _).insert _) (fun z hz => (hgint z hz).isAlgebraic) ch.adjoin_eq_top ch.A' ch.A'_eq
  have hsame : PowSameIntegralClosure ch.A' 1 (ch.extendIdeal c) (ch.extendIdeal c) := by unfold PowSameIntegralClosure; rw [pow_one]
  obtain ⟨μ, n, hn, hres, hAO, hrest⟩ := chartIdealCentreExtends k K D X W V hX hW hV c hc L ch (ch.extendIdeal c) hsame E hE hEV hAE ν hν
  refine ⟨hA'c.1, μ, n, hn, hres, hAO, fun Bq hA'Bq hBqμ hcond A'' hA'' => ?_⟩
  obtain ⟨e, hesec, he0, hint⟩ := hcond

  have hkμ : ∀ c : k, c ≠ 0 → μ (algebraMap k L c) = 0 := by
    intro c hc0
    rw [IsScalarTower.algebraMap_apply k K L, hres, val_algebraMap_base_eq_zero_of_isNormalizedValuationOf hν c hc0, nsmul_zero]
  set Oμ := nonnegSubalgebraOfAddValuation μ hkμ
  have hOv : IsValuationSubalgebra Oμ := mem_or_inv_mem_nonnegSubalgebraOfAddValuation μ hkμ
  have hON : IsNormal Oμ := (hb.val hOv).2.1
  have hBqO : Bq ≤ Oμ := fun x hx => hBqμ x hx
  have hmemA'' : ∀ x, x ∈ A'' ↔ IsIntegral Bq x := fun x => by rw [← SetLike.mem_coe, hA'']; rfl
  have hintO : ∀ y, IsIntegral Bq y → y ∈ Oμ := fun y hy =>
    mem_of_isIntegral_of_normal hON (Subalgebra.inclusion hBqO) (fun r => rfl) hy
  have hA''O : ∀ z : A'', 0 ≤ μ (z : L) := fun z => hintO _ ((hmemA'' _).1 z.2)

  set eL := algebraMap K L e with heL
  have heL0 : eL ≠ 0 := (map_ne_zero _).2 he0
  have heLA' : eL ∈ ch.A' := kummerChart_algebraMap_mem_integralClosure' ch hesec.1
  have hdiv : ∀ x ∈ ch.extendIdeal c, IsIntegral Bq ((x : L) / eL) := by
    intro x hx
    refine Submodule.span_induction (p := fun (y : ch.A') _ => IsIntegral Bq ((y : L) / eL)) ?_ ?_ ?_ ?_ hx
    · rintro z ⟨f, hf, hz⟩; rw [hz]; exact hint f hf
    · simp only [ZeroMemClass.coe_zero, zero_div]; exact isIntegral_zero
    · intro a b _ _ ha hb'; rw [Subalgebra.coe_add, add_div]; exact ha.add hb'
    · intro r a _ ha
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
      exact (isIntegral_algebraMap (R := Bq) (A := L) (x := ⟨r, hA'Bq r.2⟩)).mul ha
  have heLmem : eL ∈ idealCarrier (ch.extendIdeal c) := ⟨⟨eL, heLA'⟩, Ideal.subset_span ⟨e, hesec, rfl⟩, rfl⟩
  have hmin : ∀ x ∈ idealCarrier (ch.extendIdeal c), μ eL ≤ μ x := by
    rintro x ⟨y, hy, rfl⟩
    have h1 := hintO _ (hdiv y hy)
    have e1 : (y : L) = (y : L) / eL * eL := (div_mul_cancel₀ _ heL0).symm
    rw [e1, AddValuation.map_mul]
    exact le_add_of_nonneg_left h1
  obtain ⟨-, -, hcentre⟩ := hrest eL heLmem heL0 hmin
  set Bq0 := Algebra.adjoin k ((ch.A' : Set L) ∪ {y | ∃ x ∈ idealCarrier (ch.extendIdeal c), y = x / eL})
  set A''0 : Subalgebra k L := (integralClosure Bq0 L).restrictScalars k with hA''0def
  have hA''0 : (A''0 : Set L) = {x | IsIntegral Bq0 x} := by
    ext x; simp only [hA''0def, Subalgebra.coe_restrictScalars, SetLike.mem_coe, mem_integralClosure_iff,
      Set.mem_ofPred_eq]
  obtain ⟨P0, hP0, hP0h, hP0mem, hP0norm⟩ := hcentre A''0 hA''0

  have hBq0A'' : Bq0 ≤ A'' := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨x, ⟨z, hz, rfl⟩, rfl⟩)
    · exact (hmemA'' y).2 (isIntegral_algebraMap (R := Bq) (A := L) (x := ⟨y, hA'Bq hy⟩))
    · exact (hmemA'' _).2 (hdiv z hz)
  have hA''0A'' : ∀ y ∈ A''0, y ∈ A'' := by
    intro y hy
    rw [hmemA'', hb.normal_val]
    intro O hO hBqO'
    have hA''O' : A'' ≤ O := fun z hz => (hb.val hO).2.1 z
      (mem_of_isIntegral_of_normal.{u} (hb.val hO).2.1 (Subalgebra.inclusion hBqO') (fun r => rfl) ((hmemA'' z).1 hz) |>
        fun h => isIntegral_algebraMap (R := O) (A := L) (x := ⟨z, h⟩))
    have hy' : IsIntegral Bq0 y := by rw [← SetLike.mem_coe, hA''0] at hy; exact hy
    exact mem_of_isIntegral_of_normal (hb.val hO).2.1 (Subalgebra.inclusion (hBq0A''.trans hA''O')) (fun r => rfl) hy'

  set P := posValueIdeal' A'' μ hA''O
  have hP : P.IsPrime := posValueIdeal'_isPrime A'' μ hA''O
  have hPmem : ∀ a : A'', a ∈ P ↔ 0 < μ (a : L) := fun a => Iff.rfl
  have hA''0O : ∀ z : A''0, 0 ≤ μ (z : L) := fun z => hA''O ⟨_, hA''0A'' _ z.2⟩
  have hloc : localizationSet k A'' P = localizationSet k A''0 P0 := by
    rw [← hP0norm.1]
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [localizationSet_eq_localizationAt hP, SetLike.mem_coe, mem_localizationAt_iff_exists_div hP]
    constructor
    · rintro ⟨a, b, hb', rfl⟩
      have hb0 : μ (b : L) = 0 := le_antisymm (not_lt.1 hb') (hA''O b)
      have hbne := coe_ne_zero_of_not_mem_prime hb'
      have e1 : (a : L) / b * b = a := div_mul_cancel₀ _ hbne
      have := congrArg μ e1
      rw [AddValuation.map_mul, hb0, add_zero] at this
      rw [this]; exact hA''O a
    · intro hy
      have hy' : y ∈ localizationSet k A''0 P0 := by rw [← hP0norm.1]; exact hy
      rw [localizationSet_eq_localizationAt hP0, SetLike.mem_coe, mem_localizationAt_iff_exists_div hP0] at hy'
      obtain ⟨a, b, hb', rfl⟩ := hy'
      refine ⟨⟨a, hA''0A'' _ a.2⟩, ⟨b, hA''0A'' _ b.2⟩, fun hbP => hb' ?_, rfl⟩
      rw [hP0mem]; exact hbP
  refine ⟨P, hP, ?_, hPmem, ⟨by rw [hloc]; exact hP0norm.1, hP0norm.2⟩⟩

  have heqloc : localizationAt A'' P = localizationAt A''0 P0 := SetLike.ext' (by rw [← localizationSet_eq_localizationAt hP, ← localizationSet_eq_localizationAt hP0, hloc])
  have hd1 : ringKrullDim (localizationAt A'' P) = (P.height : WithBot ℕ∞) := by
    letI : Algebra A'' (localizationAt A'' P) := (Subalgebra.inclusion (le_localizationAt A'' P)).toRingHom.toAlgebra
    have hl := Localizations.isLocalizationAtPrime_localizationAt hP (le_localizationAt A'' P)
    exact IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt A'' P)
  have hd0 : ringKrullDim (localizationAt A''0 P0) = (P0.height : WithBot ℕ∞) := by
    letI : Algebra A''0 (localizationAt A''0 P0) := (Subalgebra.inclusion (le_localizationAt A''0 P0)).toRingHom.toAlgebra
    have hl := Localizations.isLocalizationAtPrime_localizationAt hP0 (le_localizationAt A''0 P0)
    exact IsLocalization.AtPrime.ringKrullDim_eq_height P0 (localizationAt A''0 P0)
  have hdeq : ringKrullDim (localizationAt A'' P) = ringKrullDim (localizationAt A''0 P0) :=
    ringKrullDim_eq_of_ringEquiv (Subalgebra.equivOfEq _ _ heqloc).toRingEquiv
  rw [hd1, hd0, hP0h] at hdeq
  exact_mod_cast hdeq

end Foliation.Curves.GlobalStep
