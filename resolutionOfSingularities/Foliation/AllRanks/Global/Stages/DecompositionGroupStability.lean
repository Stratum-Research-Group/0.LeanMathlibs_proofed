import Foliation.AllRanks.Global.Stages.DominatingLocalRingFiniteness

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Stable

variable (K : IntermediateField k E)

theorem autImage_eq_of_autStable {σ : E ≃ₐ[K] E} {C : Subalgebra k E} (h1 : ∀ y ∈ C, σ y ∈ C)
    (h2 : ∀ y ∈ C, σ⁻¹ y ∈ C) : autImage K σ C = C := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact h1 z hz
  · intro hy
    refine ⟨σ⁻¹ y, h2 y hy, ?_⟩
    show σ (σ⁻¹ y) = y
    show (σ * σ⁻¹) y = y
    rw [mul_inv_cancel]; rfl

theorem aut_apply_mem_awayE_of_autStable {σ : E ≃ₐ[K] E} {N : Subalgebra k E} {h : E} (hN : ∀ y ∈ N, σ y ∈ N) (hh : σ h = h) :
    ∀ y ∈ awayE N h, σ y ∈ awayE N h := by
  have hle : (awayE N h).map (σ.toAlgHom.restrictScalars k) ≤ awayE N h := by
    unfold awayE
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · exact Algebra.subset_adjoin (Or.inl (hN z hz))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      show σ h⁻¹ ∈ _
      rw [map_inv₀, hh]
      exact Algebra.subset_adjoin (Or.inr rfl)
  exact fun y hy => hle ⟨y, hy, rfl⟩

end Stable

theorem mem_nonUnits_iff_of_dominates {W X : Subalgebra k E} (hd : Dominates W X) {a : E} (ha : a ∈ X) :
    a ∈ nonUnits W ↔ a ∈ nonUnits X := by
  constructor
  · intro hW
    by_contra hX
    have hU : IsUnitIn X a := by
      by_contra hU; exact hX ⟨ha, hU⟩
    exact hW.2 ⟨hW.1, hU.2.1, hd.1 hU.2.2⟩
  · exact fun h => hd.2 h

theorem prime_eq_trace_of_orbit {K : IntermediateField k E} (hKE : Algebra.IsAlgebraic K E) (D : Subgroup (E ≃ₐ[K] E))
    {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) (B0 A1 : Subalgebra k E) (hA1B0 : A1 ≤ B0)
    (hB0V : B0 ≤ localizationAt R P)
    (hstab : ∀ σ ∈ D, ∀ y ∈ B0, σ y ∈ B0)
    (hnonU : ∀ σ ∈ D, ∀ y ∈ B0, (σ y ∈ nonUnits (localizationAt R P) ↔ y ∈ nonUnits (localizationAt R P)))
    (hinv : ∀ y ∈ B0, (∀ σ ∈ D, σ y = y) → y ∈ A1)
    (hint : ∀ y ∈ B0, IsIntegral A1 y)
    (q : Ideal B0) (hq : q.IsPrime)
    (htr : ∀ y ∈ A1, (y ∈ idealSet q ↔ y ∈ nonUnits (localizationAt R P))) :
    ∀ y, y ∈ idealSet q ↔ y ∈ B0 ∧ y ∈ nonUnits (localizationAt R P) := by

  have hsub : ∀ y ∈ idealSet q, y ∈ nonUnits (localizationAt R P) := by
    intro y hyq
    have hyB : y ∈ B0 := coe_mem_of_mem_idealSet hyq
    by_contra hyN
    set t := galoisOrbitProd K hKE D y with ht
    have htB : t ∈ B0 := galoisOrbitProd_induction K hKE D y (· ∈ B0) B0.one_mem
      (fun _ _ ha hb => B0.mul_mem ha hb) (fun σ hσ => hstab σ hσ y hyB)
    have htA : t ∈ A1 := hinv t htB (fun σ hσ => apply_galoisOrbitProd K hKE D y hσ)
    obtain ⟨rest, he, hrest⟩ : ∃ rest, t = y * rest ∧ rest ∈ B0 := by
      refine ⟨_, galoisOrbitProd_eq_mul_prod_erase K hKE D y, ?_⟩
      apply Subalgebra.prod_mem
      intro z hz
      have hz' := Finset.mem_of_mem_erase hz
      rw [Set.Finite.mem_toFinset] at hz'
      obtain ⟨σ, hσ, rfl⟩ := hz'
      exact hstab σ hσ y hyB
    have htq : t ∈ idealSet q := by
      rw [he, mul_comm]; exact mul_mem_idealSet_of_mem hrest hyq
    have htN : t ∈ nonUnits (localizationAt R P) := (htr t htA).1 htq
    have htU : t ∈ localizationAt R P ∧ t ∉ nonUnits (localizationAt R P) :=
      galoisOrbitProd_induction K hKE D y (fun z => z ∈ localizationAt R P ∧ z ∉ nonUnits (localizationAt R P))
        ⟨(localizationAt R P).one_mem, not_mem_nonUnits_of_inv_mem one_ne_zero (by rw [inv_one]; exact (localizationAt R P).one_mem)⟩
        (fun a b ha hb => by
          obtain ⟨ha0, hai⟩ := inv_mem_of_not_mem_nonUnits ha.1 ha.2
          obtain ⟨hb0, hbi⟩ := inv_mem_of_not_mem_nonUnits hb.1 hb.2
          refine ⟨(localizationAt R P).mul_mem ha.1 hb.1, not_mem_nonUnits_of_inv_mem (mul_ne_zero ha0 hb0) ?_⟩
          rw [mul_inv]; exact (localizationAt R P).mul_mem hai hbi)
        (fun σ hσ => ⟨hB0V (hstab σ hσ y hyB), fun h1 => hyN ((hnonU σ hσ y hyB).1 h1)⟩)
    exact htU.2 htN

  have hq0 : (maximalIdealComapOfLocAt P hP B0 hB0V).IsPrime := traceIdeal_isPrime P hP B0 hB0V
  have hle : q ≤ maximalIdealComapOfLocAt P hP B0 hB0V := by
    intro z hz
    exact (mem_traceIdeal_iff P hP B0 hB0V z z.2).2 (hsub z ⟨z, hz, rfl⟩)
  letI : Algebra A1 B0 := KummerCharts.algebraOfLE hA1B0
  have hcomap : Ideal.under A1 q = Ideal.under A1 (maximalIdealComapOfLocAt P hP B0 hB0V) := by
    ext a
    rw [Ideal.mem_under, Ideal.mem_under]
    have e : ((algebraMap A1 B0 a : B0) : E) = (a : E) := rfl
    constructor
    · intro h1
      have h2 : (a : E) ∈ idealSet q := ⟨_, h1, e⟩
      exact (mem_traceIdeal_iff P hP B0 hB0V _ _).2 ((htr a a.2).1 h2)
    · intro h1
      have h2 : (a : E) ∈ nonUnits (localizationAt R P) := (mem_traceIdeal_iff P hP B0 hB0V _ _).1 h1
      obtain ⟨z, hz, hze⟩ := (htr a a.2).2 h2
      have : z = algebraMap A1 B0 a := Subtype.ext (by rw [hze]; rfl)
      rw [← this]; exact hz
  have heq : q = maximalIdealComapOfLocAt P hP B0 hB0V := by
    apply le_antisymm hle
    intro z hz
    by_contra hzq
    have hzint : IsIntegral A1 z := by
      have h1 := hint z z.2
      obtain ⟨p, hpm, hp⟩ := h1
      refine ⟨p, hpm, ?_⟩
      apply Subtype.ext
      have : ((Polynomial.eval₂ (algebraMap A1 B0) z p : B0) : E) = Polynomial.eval₂ (algebraMap A1 E) (z : E) p := by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
        push_cast
        rfl
      rw [this]; exact hp
    have := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A1) hle ⟨hz, hzq⟩ hzint
    rw [hcomap] at this
    exact lt_irrefl _ this
  intro y
  rw [heq]
  exact mem_idealSet_traceIdeal_iff P hP B0 hB0V y

theorem prime_awayE_ext_of_contraction {B : Subalgebra k E} {h : E} (hh : h ∈ B) (hh0 : h ≠ 0) {Q1 Q2 : Ideal (awayE B h)}
    (hQ1 : Q1.IsPrime) (hQ2 : Q2.IsPrime) (htr : idealSet Q1 ∩ (B : Set E) = idealSet Q2 ∩ (B : Set E)) : Q1 = Q2 := by
  have hhC : h ∈ awayE B h := subalgebra_le_awayE B h hh
  have hiC : h⁻¹ ∈ awayE B h := inv_mem_awayE_self B h
  have key : ∀ Q : Ideal (awayE B h), Q.IsPrime → ∀ y ∈ awayE B h,
      (y ∈ idealSet Q ↔ ∃ b ∈ B, ∃ n : ℕ, y = b * h⁻¹ ^ n ∧ b ∈ idealSet Q) := by
    intro Q hQ y hy
    obtain ⟨b, hb, n, rfl⟩ := exists_mul_inv_pow_of_mem_awayE hh hh0 hy
    constructor
    · intro h1
      refine ⟨b, hb, n, rfl, ?_⟩
      have e : b = (b * h⁻¹ ^ n) * h ^ n := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hh0, one_pow, mul_one]
      rw [e, mul_comm]
      exact CentreLocus.mul_mem_idealSet ((awayE B h).pow_mem hhC n) h1
    · rintro ⟨b', hb', n', e, h1⟩
      rw [e, mul_comm]
      exact CentreLocus.mul_mem_idealSet ((awayE B h).pow_mem hiC n') h1
  have hiff : ∀ y, y ∈ idealSet Q1 ↔ y ∈ idealSet Q2 := by
    intro y
    by_cases hy : y ∈ awayE B h
    · rw [key Q1 hQ1 y hy, key Q2 hQ2 y hy]
      constructor
      · rintro ⟨b, hb, n, e, h1⟩
        have : b ∈ idealSet Q2 ∩ (B : Set E) := by rw [← htr]; exact ⟨h1, hb⟩
        exact ⟨b, hb, n, e, this.1⟩
      · rintro ⟨b, hb, n, e, h1⟩
        have : b ∈ idealSet Q1 ∩ (B : Set E) := by rw [htr]; exact ⟨h1, hb⟩
        exact ⟨b, hb, n, e, this.1⟩
    · exact ⟨fun h1 => absurd (coe_mem_of_mem_idealSet h1) hy, fun h1 => absurd (coe_mem_of_mem_idealSet h1) hy⟩
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, hwe⟩ := (hiff z).1 ⟨z, hz, rfl⟩
    rwa [Subtype.ext hwe] at hw
  · intro hz
    obtain ⟨w, hw, hwe⟩ := (hiff z).2 ⟨z, hz, rfl⟩
    rwa [Subtype.ext hwe] at hw

end Foliation.AllRanks.Global.Stages.QuotientChart
