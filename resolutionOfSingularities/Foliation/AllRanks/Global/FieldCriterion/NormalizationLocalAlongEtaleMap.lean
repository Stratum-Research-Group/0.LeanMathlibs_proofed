import Foliation.AllRanks.Global.FieldCriterion.NormalizationLocalTransport
import Foliation.AllRanks.Global.FieldCriterion.ZariskiMainGoingUpSubalgebras

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Stages Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_fracE_of_mem_adjoin {B : Subalgebra k E} {y : E} (hy : y ∈ IntermediateField.adjoin k (B : Set E)) :
    y ∈ fracE B := by
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hy
  obtain ⟨r, hr, s, hs, rfl⟩ := hy
  by_cases hs0 : s = 0
  · refine ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, ?_⟩
    rw [hs0, div_zero, zero_div]
  · exact ⟨r, hr, s, hs, hs0, rfl⟩

theorem mem_adjoin_of_mem_locE {A : Subalgebra k E} {P : Ideal A} (hP : P.IsPrime) {x : E} (hx : x ∈ locE A P) :
    x ∈ IntermediateField.adjoin k (A : Set E) := by
  obtain ⟨a, b, -, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP).1 hx
  exact div_mem (IntermediateField.subset_adjoin k _ a.2) (IntermediateField.subset_adjoin k _ b.2)

theorem isMaximal_of_isIntegral_liesOver_maximal {D DB : Subalgebra k E} (h : D ≤ DB) (hint : ∀ y ∈ DB, IsIntegral D y) (N : Ideal DB)
    (hN : N.IsPrime) (M : Ideal D) (hM : M.IsMaximal) (hc : ∀ d : D, Subalgebra.inclusion h d ∈ N ↔ d ∈ M) :
    N.IsMaximal := by
  letI : Algebra D DB := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let φ : DB →ₐ[D] E := { DB.val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral D DB := ⟨fun y => (isIntegral_algHom_iff φ Subtype.val_injective).1 (hint y y.2)⟩
  haveI := hN
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := D) N ?_
  have : Ideal.under D N = M := by
    ext d; exact hc d
  rw [this]; exact hM

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

theorem normalizationLocalAlongEtale [Desingularization.PerfectBaseField k] : NormalizationLocalAlongEtale K := by
  intro R A B P Q hP hQ hBn hAB htr hEt hdom hz
  obtain ⟨M, hM, hAD⟩ := hz

  have hQQ : ∀ a : A, a ∉ P → (⟨a, hAB a.2⟩ : B) ∉ Q := by
    intro a ha haQ
    apply ha
    have : (a : E) ∈ idealSet P := by rw [← htr]; exact ⟨⟨_, haQ, rfl⟩, a.2⟩
    obtain ⟨q, hq, hqa⟩ := this
    rwa [show a = q from Subtype.ext hqa.symm]
  have hQQ' : ∀ a : A, a ∈ P → (⟨a, hAB a.2⟩ : B) ∈ Q := by
    intro a ha
    have : (a : E) ∈ idealSet Q := (htr.symm ▸ (⟨a, ha, rfl⟩ : (a : E) ∈ idealSet P) : (a : E) ∈ idealSet Q ∩ (A : Set E)).1
    obtain ⟨q, hq, hqa⟩ := this
    rwa [show (⟨a, hAB a.2⟩ : B) = q from Subtype.ext hqa.symm]
  have hAPBQ : locE A P ≤ locE B Q := locE_mono_of_prime_trace hAB hQQ
  have hDAP : ∀ d ∈ integralClosureIn K R (IntermediateField.adjoin k (A : Set E)), d ∈ locE A P := by
    intro d hd; rw [hAD]; exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization _ M hd
  have hRAP : Statement.mapToExtension K R ≤ locE A P := hdom.1
  have hRD : Statement.mapToExtension K R ≤ integralClosureIn K R (IntermediateField.adjoin k (A : Set E)) := by
    intro x hx
    rw [mem_integralClosureIn_iff]
    exact ⟨isIntegral_algebraMap (R := Statement.mapToExtension K R) (A := E) (x := ⟨x, hx⟩), mem_adjoin_of_mem_locE hP (hRAP hx)⟩
  have hDint : ∀ d ∈ integralClosureIn K R (IntermediateField.adjoin k (A : Set E)), IsIntegral (Statement.mapToExtension K R) d :=
    fun d hd => ((mem_integralClosureIn_iff K R _ d).1 hd).1
  have hAB' : IntermediateField.adjoin k (A : Set E) ≤ IntermediateField.adjoin k (B : Set E) :=
    IntermediateField.adjoin.mono _ _ _ hAB
  have hDDB : integralClosureIn K R (IntermediateField.adjoin k (A : Set E)) ≤
      integralClosureIn K R (IntermediateField.adjoin k (B : Set E)) := by
    intro d hd
    rw [mem_integralClosureIn_iff] at hd ⊢
    exact ⟨hd.1, hAB' hd.2⟩
  have hRBQ : Statement.mapToExtension K R ≤ locE B Q := hRAP.trans hAPBQ

  let UB : Set E := {s | s ∈ B ∧ s ∉ idealSet Q}
  have hUB1 : (1 : E) ∈ UB := ⟨B.one_mem, fun ⟨q, hq, hq1⟩ => hQ.ne_top ((Ideal.eq_top_iff_one _).2
    (by rwa [show q = 1 from Subtype.ext hq1] at hq))⟩
  have hUBm : ∀ a ∈ UB, ∀ b ∈ UB, a * b ∈ UB := by
    rintro a ⟨ha, haQ⟩ b ⟨hb, hbQ⟩
    refine ⟨B.mul_mem ha hb, ?_⟩
    rintro ⟨q, hq, hqe⟩
    have : (⟨a, ha⟩ : B) * ⟨b, hb⟩ ∈ Q := by rwa [show (⟨a, ha⟩ : B) * ⟨b, hb⟩ = q from Subtype.ext hqe.symm]
    rcases hQ.mem_or_mem this with h | h
    · exact haQ ⟨_, h, rfl⟩
    · exact hbQ ⟨_, h, rfl⟩
  have hBden : ∀ c ∈ locE B Q, ∃ a ∈ UB, a * c ∈ B := by
    intro c hc
    obtain ⟨b, s, hs, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hQ).1 hc
    refine ⟨s, ⟨s.2, fun ⟨q, hq, hqs⟩ => hs (by rwa [show s = q from Subtype.ext hqs.symm])⟩, ?_⟩
    rw [mul_div_cancel₀ _ (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem hs)]; exact b.2
  have hBQint : ∀ y ∈ IntermediateField.adjoin k (B : Set E), IsIntegral (locE B Q) y → y ∈ locE B Q := by
    intro y hyL hyi
    obtain ⟨a, ⟨haB, haQ⟩, hai⟩ := exists_mul_isIntegral_of_denominators (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization B Q) UB (fun x hx => hx.1) hUB1 hUBm
      hBden hyi
    have ha0 : a ≠ 0 := by rintro rfl; exact haQ ⟨0, Q.zero_mem, rfl⟩
    have hfr : a * y ∈ fracE B :=
      mem_fracE_of_mem_adjoin (mul_mem (IntermediateField.subset_adjoin k _ haB) hyL)
    have hayB : a * y ∈ B := hBn.2 _ hfr hai
    have : y = (a * y) / a := by field_simp
    rw [this]
    exact (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hQ).2 ⟨⟨_, hayB⟩, ⟨a, haB⟩, fun h => haQ ⟨_, h, rfl⟩, rfl⟩
  have hDBBQ : integralClosureIn K R (IntermediateField.adjoin k (B : Set E)) ≤ locE B Q := by
    intro y hy
    rw [mem_integralClosureIn_iff] at hy
    exact hBQint y hy.2 (isIntegral_of_le_subalgebra hRBQ hy.1)

  haveI : IsLocalRing (locE B Q) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hQ)
  let N : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))) :=
    (IsLocalRing.maximalIdeal (locE B Q)).comap (Subalgebra.inclusion hDBBQ)
  have hNp : N.IsPrime := Ideal.IsPrime.comap _
  have hmemN : ∀ y, y ∈ N ↔ ¬ IsUnitIn (locE B Q) (y : E) := by
    intro y
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).isU_iff,
      Subalgebra.coe_inclusion]

  have hunitD : ∀ d : integralClosureIn K R (IntermediateField.adjoin k (A : Set E)),
      IsUnitIn (locE B Q) (d : E) ↔ d ∉ M := by
    intro d
    rw [← Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hM.isPrime d]
    constructor
    · intro hU
      by_contra hn
      have hd : (d : E) ∈ locE A P := hDAP d d.2
      obtain ⟨a, s, hs, hds⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP).1 hd
      have ha : a ∈ P := by
        by_contra ha
        apply hn
        have h1 : IsUnitIn (locE A P) (d : E) := by rw [hds]; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_div_localizationAt hP ha hs
        rw [hAD] at h1; exact h1
      exact not_isUnitIn_localizationAt_div_of_mem_prime hQ (a := ⟨a, hAB a.2⟩) (b := ⟨s, hAB s.2⟩) (hQQ' a ha) (hQQ s hs) hds hU
    · intro hU
      have hU' : IsUnitIn (locE A P) (d : E) := by rw [hAD]; exact hU
      exact isUnitIn_of_le_subalgebra' hAPBQ hU'

  have hNmax : N.IsMaximal := isMaximal_of_isIntegral_liesOver_maximal hDDB
    (fun y hy => isIntegral_of_le_subalgebra hRD ((mem_integralClosureIn_iff K R _ y).1 hy).1) N hNp M hM
    (fun d => by rw [hmemN, Subalgebra.coe_inclusion, hunitD, not_not])
  refine ⟨N, hNmax, le_antisymm ?_ ?_⟩
  ·
    intro x hx
    obtain ⟨b, s, hs, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hQ).1 hx
    obtain ⟨-, g, hgB, hgQ, hEtS⟩ := hEt
    have hg0 : g ≠ 0 := by rintro rfl; exact hgQ ⟨0, Q.zero_mem, rfl⟩
    have hginv : g⁻¹ ∈ locE B Q :=
      ((Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨g, hgB⟩).2 (fun h => hgQ ⟨_, h, rfl⟩)).2.2
    have hSBQ : awayE B g ≤ locE B Q :=
      CoarseIdeal.awayE_le (fun y hy => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization B Q hy) hginv
    let QS : Ideal (awayE B g) := (IsLocalRing.maximalIdeal (locE B Q)).comap (Subalgebra.inclusion hSBQ)
    have hQS : QS.IsPrime := Ideal.IsPrime.comap _
    obtain ⟨r, hrS, hrQ, hri, hall⟩ := exists_integral_pow_mul_of_isEtaleOver hEtS QS hQS
    have hrU : IsUnitIn (locE B Q) r := by
      by_contra hn
      apply hrQ
      refine ⟨⟨r, hrS⟩, ?_, rfl⟩
      show Subalgebra.inclusion hSBQ ⟨r, hrS⟩ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).isU_iff, Subalgebra.coe_inclusion]
      exact hn
    have hBS : B ≤ awayE B g := subalgebra_le_awayE B g
    obtain ⟨m₁, hm₁⟩ := hall b (hBS b.2)
    obtain ⟨m₂, hm₂⟩ := hall s (hBS s.2)
    have hn₁ : IsIntegral A (r ^ (m₁ + m₂) * b) := by
      rw [pow_add, mul_comm (r ^ m₁) (r ^ m₂), mul_assoc]; exact (hri.pow m₂).mul hm₁
    have hn₂ : IsIntegral A (r ^ (m₁ + m₂) * s) := by
      rw [pow_add, mul_assoc]; exact (hri.pow m₁).mul hm₂

    let UD : Set E := {e | e ∈ integralClosureIn K R (IntermediateField.adjoin k (A : Set E)) ∧ IsUnitIn (locE A P) e}
    have hUD1 : (1 : E) ∈ UD := ⟨one_mem _, one_mem _, one_ne_zero, by simpa using one_mem (locE A P)⟩
    have hUDm : ∀ a ∈ UD, ∀ b ∈ UD, a * b ∈ UD := fun a ha b hb => ⟨mul_mem ha.1 hb.1, isUnitIn_mul_of_isUnitIn_of_isUnitIn ha.2 hb.2⟩
    have hDden : ∀ c ∈ locE A P, ∃ a ∈ UD, a * c ∈ integralClosureIn K R (IntermediateField.adjoin k (A : Set E)) := by
      intro c hc
      rw [hAD] at hc
      obtain ⟨d, e, he, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hM.isPrime).1 hc
      refine ⟨e, ⟨e.2, ?_⟩, ?_⟩
      · rw [hAD]; exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hM.isPrime e).2 he
      · rw [mul_div_cancel₀ _ (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem he)]; exact d.2
    have hDT : integralClosureIn K R (IntermediateField.adjoin k (A : Set E)) ≤ locE A P := hDAP
    obtain ⟨a₁, ha₁, hi₁⟩ := exists_mul_isIntegral_of_denominators hDT UD (fun x hx => hx.1) hUD1 hUDm hDden
      (isIntegral_of_le_subalgebra (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization A P) hn₁)
    obtain ⟨a₂, ha₂, hi₂⟩ := exists_mul_isIntegral_of_denominators hDT UD (fun x hx => hx.1) hUD1 hUDm hDden
      (isIntegral_of_le_subalgebra (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization A P) hn₂)
    have hR₁ : IsIntegral (Statement.mapToExtension K R) (a₂ * (a₁ * (r ^ (m₁ + m₂) * b))) :=
      (hDint a₂ ha₂.1).mul (isIntegral_trans_of_le_subalgebra hRD hDint hi₁)
    have hR₂ : IsIntegral (Statement.mapToExtension K R) (a₁ * (a₂ * (r ^ (m₁ + m₂) * s))) :=
      (hDint a₁ ha₁.1).mul (isIntegral_trans_of_le_subalgebra hRD hDint hi₂)
    have hrL : r ∈ IntermediateField.adjoin k (B : Set E) := by
      have : awayE B g ≤ (IntermediateField.adjoin k (B : Set E)).toSubalgebra := by
        apply CoarseIdeal.awayE_le (fun y hy => IntermediateField.subset_adjoin k _ hy)
        exact (IntermediateField.adjoin k (B : Set E)).inv_mem (IntermediateField.subset_adjoin k _ hgB)
      exact this hrS
    have hDL : ∀ d ∈ integralClosureIn K R (IntermediateField.adjoin k (A : Set E)), d ∈ IntermediateField.adjoin k (B : Set E) :=
      fun d hd => hAB' ((mem_integralClosureIn_iff K R _ d).1 hd).2
    have hbL : (b : E) ∈ IntermediateField.adjoin k (B : Set E) := IntermediateField.subset_adjoin k _ b.2
    have hsL : (s : E) ∈ IntermediateField.adjoin k (B : Set E) := IntermediateField.subset_adjoin k _ s.2
    have hnum : a₂ * (a₁ * (r ^ (m₁ + m₂) * b)) ∈ integralClosureIn K R (IntermediateField.adjoin k (B : Set E)) := by
      rw [mem_integralClosureIn_iff]
      exact ⟨hR₁, mul_mem (hDL _ ha₂.1) (mul_mem (hDL _ ha₁.1) (mul_mem (pow_mem hrL _) hbL))⟩
    have hden : a₁ * (a₂ * (r ^ (m₁ + m₂) * s)) ∈ integralClosureIn K R (IntermediateField.adjoin k (B : Set E)) := by
      rw [mem_integralClosureIn_iff]
      exact ⟨hR₂, mul_mem (hDL _ ha₁.1) (mul_mem (hDL _ ha₂.1) (mul_mem (pow_mem hrL _) hsL))⟩
    have hsU : IsUnitIn (locE B Q) (s : E) := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ s).2 hs
    have ha₁U : IsUnitIn (locE B Q) a₁ := isUnitIn_of_le_subalgebra' hAPBQ ha₁.2
    have ha₂U : IsUnitIn (locE B Q) a₂ := isUnitIn_of_le_subalgebra' hAPBQ ha₂.2
    have hdenU : IsUnitIn (locE B Q) (a₁ * (a₂ * (r ^ (m₁ + m₂) * s))) :=
      isUnitIn_mul_of_isUnitIn_of_isUnitIn ha₁U (isUnitIn_mul_of_isUnitIn_of_isUnitIn ha₂U (isUnitIn_mul_of_isUnitIn_of_isUnitIn (isUnitIn_pow_of_isUnitIn hrU _) hsU))
    have hfac0 : a₁ * a₂ * r ^ (m₁ + m₂) ≠ 0 := (isUnitIn_mul_of_isUnitIn_of_isUnitIn (isUnitIn_mul_of_isUnitIn_of_isUnitIn ha₁U ha₂U) (isUnitIn_pow_of_isUnitIn hrU _)).2.1
    refine (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hNp).2 ⟨⟨_, hnum⟩, ⟨_, hden⟩, fun h => (hmemN _).1 h hdenU, ?_⟩
    show (b : E) / s = a₂ * (a₁ * (r ^ (m₁ + m₂) * b)) / (a₁ * (a₂ * (r ^ (m₁ + m₂) * s)))
    rw [show a₂ * (a₁ * (r ^ (m₁ + m₂) * (b : E))) = (a₁ * a₂ * r ^ (m₁ + m₂)) * b by ring,
      show a₁ * (a₂ * (r ^ (m₁ + m₂) * (s : E))) = (a₁ * a₂ * r ^ (m₁ + m₂)) * s by ring,
      mul_div_mul_left _ _ hfac0]
  · intro x hx
    obtain ⟨d, e, he, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hNp).1 hx
    have heU : IsUnitIn (locE B Q) (e : E) := by
      by_contra hn; exact he ((hmemN e).2 hn)
    rw [div_eq_mul_inv]
    exact mul_mem (hDBBQ d.2) heU.2.2

theorem normalizationLocalAfterConjugateEtale [Desingularization.PerfectBaseField k] : NormalizationLocalAfterConjugateEtale K X π := normalizationLocalAfterConjugateEtale_of_alongEtale K X π (normalizationLocalAlongEtale K)

end Foliation.AllRanks.Global.FieldCriterion

end
