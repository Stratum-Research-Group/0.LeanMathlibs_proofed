import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDefiningEquationPrime
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K} {U : PointSpace k K}

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K} :
    x ∈ localizationAt A q ↔ ∃ a b : A, b ∉ q ∧ x = a / b := by
  have h1 : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).1 hq.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hq.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hq.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A q a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {q : Ideal A} {b : A} (hb : b ∉ q) : IsUnitIn (localizationAt A q) (b : K) :=
  ⟨le_localizationAt _ q b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

noncomputable def quotientLift (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (a : c.A) : c.S :=
  Function.surjInv Ideal.Quotient.mk_surjective (c.fch.ι a)

theorem mk_quotientLift (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (a : c.A) :
    Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (quotientLift c a) = c.fch.ι a :=
  Function.surjInv_eq _ _

theorem exists_prod_coordinate_pow_eq_mul (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hα : c.C.α i ≠ 0) :
    ∃ w : c.A, (∏ j, c.xA j ^ c.C.α j) = c.xA i * w := by
  have h1 : c.xA i ^ c.C.α i ∣ ∏ j, c.xA j ^ c.C.α j :=
    Finset.dvd_prod_of_mem (fun j => c.xA j ^ c.C.α j) (Finset.mem_univ i)
  exact (dvd_pow_self _ hα).trans h1

theorem span_definingEquation_le_span_p_coord (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hα : c.C.α i ≠ 0) :
    Ideal.span {c.C.definingEquation p} ≤ Ideal.span {(p : c.S), c.C.coord i} :=
  (Ideal.span_singleton_le_iff_mem _).2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.definingEquation_mem_span_natCast_coord p c.C hα)

theorem monomial_mem_span_p_coord (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hα : c.C.α i ≠ 0) :
    c.C.monomial ∈ Ideal.span {(p : c.S), c.C.coord i} := by
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_prod_coord_pow_eq_coord_mul_of_exponent_ne_zero c.C hα
  show ∏ j, c.C.coord j ^ c.C.α j ∈ _
  rw [hw]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem exists_eq_coordinate_mul_iff (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hα : c.C.α i ≠ 0) (a : c.A) :
    (∃ b : c.A, a = c.xA i * b) ↔ quotientLift c a ∈ Ideal.span {(p : c.S), c.C.coord i} := by
  have hFI := span_definingEquation_le_span_p_coord c hα
  constructor
  · rintro ⟨b, rfl⟩
    have h1 : quotientLift c (c.xA i * b) - c.C.coord i * quotientLift c b ∈ Ideal.span {c.C.definingEquation p} := by
      rw [← Ideal.Quotient.eq, mk_quotientLift, map_mul, map_mul, mk_quotientLift, c.hx i]
    have h2 : quotientLift c (c.xA i * b) = (quotientLift c (c.xA i * b) - c.C.coord i * quotientLift c b) + c.C.coord i * quotientLift c b := by ring
    rw [h2]
    exact add_mem (hFI h1) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · intro h
    obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h
    obtain ⟨w', hw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_natCast_eq_definingEquation_add_coord_mul p c.C hα
    set hh := u * w' + w
    have e1 : c.fch.ι a = Ideal.Quotient.mk _ (c.C.coord i) * Ideal.Quotient.mk _ hh := by
      rw [← mk_quotientLift, ← map_mul, Ideal.Quotient.eq, ← huw, hw']
      have : u * (c.C.definingEquation p + c.C.coord i * w') + w * c.C.coord i - c.C.coord i * (u * w' + w) = u * c.C.definingEquation p := by ring
      rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    obtain ⟨b0, y, hb⟩ := (c.fch.modπ 1).1 hh
    have e2 : c.fch.ι (a - c.xA i * b0) = Ideal.Quotient.mk _ (c.C.monomial ^ 1 * (c.C.coord i * y)) := by
      rw [map_sub, map_mul, e1, c.hx i, ← mul_sub, hb, ← map_mul]
      congr 1; ring
    have hmem := (c.fch.modπ 1).2 (a - c.xA i * b0) ⟨_, e2⟩
    rw [pow_one] at hmem
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    obtain ⟨w'', hw''⟩ := exists_prod_coordinate_pow_eq_mul c hα
    refine ⟨b0 + z * w'', ?_⟩
    have : a = (a - c.xA i * b0) + c.xA i * b0 := by ring
    rw [this, ← hz, hw'']; ring

theorem exists_prime_over_of_coordinate_mem (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hα : c.C.α i ≠ 0) (q : Ideal c.A) [q.IsPrime]
    (hxq : c.xA i ∈ q) :
    ∃ Q : Ideal c.S, Q.IsPrime ∧ (∀ a : c.A, quotientLift c a ∈ Q ↔ a ∈ q) ∧ c.C.definingEquation p ∈ Q ∧ c.C.coord i ∈ Q ∧
      (∀ μ : c.S, ∃ m : c.A, (μ ∈ Q ↔ m ∈ q) ∧ ∃ y : c.S,
        Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) μ - c.fch.ι m = Ideal.Quotient.mk _ (c.C.monomial ^ 1 * y)) := by
  classical
  let xq : c.S ⧸ Ideal.span {c.C.definingEquation p} := Ideal.Quotient.mk _ c.C.monomial
  let f1 : c.A →+* (c.S ⧸ Ideal.span {c.C.definingEquation p}) ⧸ Ideal.span {xq} := (Ideal.Quotient.mk _).comp c.fch.ι
  have hf1 : Function.Surjective f1 := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, hxy⟩ := (c.fch.modπ 1).1 s
    refine ⟨x, ?_⟩
    show Ideal.Quotient.mk _ (c.fch.ι x) = _
    rw [Ideal.Quotient.eq, ← neg_sub, hxy, pow_one, map_mul]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hπq : Ideal.span {∏ j, c.xA j ^ c.C.α j} ≤ q := by
    obtain ⟨w, hw⟩ := exists_prod_coordinate_pow_eq_mul c hα
    rw [Ideal.span_singleton_le_iff_mem, hw]
    exact Ideal.mul_mem_right _ _ hxq
  have hker : RingHom.ker f1 ≤ RingHom.ker (Ideal.Quotient.mk q) := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    rw [Ideal.mk_ker]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz := (c.fch.modπ 1).2 x ⟨y, by
      show c.fch.ι x = _
      rw [← ha, pow_one, map_mul, mul_comm]⟩
    rw [pow_one] at hz
    exact hπq hz
  let φ := f1.liftOfSurjective hf1 ⟨Ideal.Quotient.mk q, hker⟩
  let Θ : c.S →+* c.A ⧸ q := φ.comp ((Ideal.Quotient.mk (Ideal.span {xq})).comp (Ideal.Quotient.mk _))
  have hφ : ∀ a, φ (f1 a) = Ideal.Quotient.mk q a := fun a =>
    RingHom.liftOfSurjective_comp_apply f1 hf1 ⟨Ideal.Quotient.mk q, hker⟩ a
  have hΘ : ∀ a, Θ (quotientLift c a) = Ideal.Quotient.mk q a := by
    intro a
    show φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (quotientLift c a))) = _
    rw [mk_quotientLift]; exact hφ a
  letI : Nontrivial (c.A ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top (inferInstance : q.IsPrime))
  refine ⟨RingHom.ker Θ, RingHom.ker_isPrime Θ, fun a => ?_, ?_, ?_, fun μ => ?_⟩
  · rw [RingHom.mem_ker, hΘ, Ideal.Quotient.eq_zero_iff_mem]
  · rw [RingHom.mem_ker]
    show φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (c.C.definingEquation p))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero]
  · rw [RingHom.mem_ker]
    show φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (c.C.coord i))) = 0
    rw [← c.hx i]
    exact (hφ _).trans (Ideal.Quotient.eq_zero_iff_mem.2 hxq)
  · obtain ⟨m, y, hmy⟩ := (c.fch.modπ 1).1 μ
    refine ⟨m, ?_, y, hmy⟩
    have : Θ μ = Ideal.Quotient.mk q m := by
      show φ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ μ)) = _
      rw [← hφ m]
      congr 1
      show _ = Ideal.Quotient.mk _ (c.fch.ι m)
      rw [Ideal.Quotient.eq, hmy, pow_one, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [RingHom.mem_ker, this, Ideal.Quotient.eq_zero_iff_mem]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
universe u

theorem logCoordIsUnitOrPrime_of_kunzRegularity (hK : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) (k : Type u) [CommRing k] :
    LogCoordIsUnitOrPrime k := by
  intro K _ _ p _ π U c R hR i hα
  have hRL : LocalizationIsRegular p c.n c.S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity (hK p)
  have hIL : CotangentLinearIndependentOfCoordsMem p c.n c.S := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity (hK p)
  obtain ⟨q, hq, rfl⟩ := hR
  by_cases hxq : c.xA i ∈ q
  · right
    have : q.IsPrime := hq
    obtain ⟨Q, hQ, hrepQ, hFQ, htQ, hμQ⟩ := exists_prime_over_of_coordinate_mem c hα q hxq
    have := hQ
    set I := Ideal.span {(p : c.S), c.C.coord i} with hI
    have hFI := span_definingEquation_le_span_p_coord c hα
    have hpQ : (p : c.S) ∈ Q := by
      obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_natCast_eq_definingEquation_add_coord_mul p c.C hα
      rw [hw]; exact Q.add_mem hFQ (Q.mul_mem_right _ htQ)
    have hx0 : ((c.xA i : c.A) : K) ≠ 0 := by
      intro h0
      have h0' : c.xA i = 0 := Subtype.ext h0
      apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.coord_not_mem_span_definingEquation p hIL c.C Q hα hFQ htQ
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← c.hx i, h0', map_zero]
    refine ⟨le_localizationAt c.A q (c.xA i).2, hx0, ?_⟩
    rintro a ha b hb ⟨e, he, hab⟩
    obtain ⟨a0, s1, hs1, rfl⟩ := (mem_localizationAt hq).1 ha
    obtain ⟨b0, s2, hs2, rfl⟩ := (mem_localizationAt hq).1 hb
    obtain ⟨e0, s3, hs3, rfl⟩ := (mem_localizationAt hq).1 he
    have n1 := coe_ne_zero_of_not_mem hs1
    have n2 := coe_ne_zero_of_not_mem hs2
    have n3 := coe_ne_zero_of_not_mem hs3
    have hKe : (a0 : K) * b0 * s3 = ((e0 * s1 * s2 : c.A) : K) * ((c.xA i : c.A) : K) := by
      push_cast
      field_simp at hab
      linear_combination hab
    have hA : a0 * b0 * s3 = c.xA i * (e0 * s1 * s2) := Subtype.ext (by
      push_cast at hKe ⊢
      linear_combination hKe)
    have hm0 : quotientLift c (a0 * b0 * s3) ∈ I := (exists_eq_coordinate_mul_iff c hα _).1 ⟨_, hA⟩
    have hm : quotientLift c s3 * quotientLift c a0 * quotientLift c b0 ∈ I := by
      have h1 : quotientLift c s3 * quotientLift c a0 * quotientLift c b0 - quotientLift c (a0 * b0 * s3) ∈ Ideal.span {c.C.definingEquation p} := by
        rw [← Ideal.Quotient.eq, map_mul, map_mul, mk_quotientLift, mk_quotientLift, mk_quotientLift, mk_quotientLift, map_mul, map_mul]; ring
      have h2 := add_mem (hFI h1) hm0
      rwa [sub_add_cancel] at h2
    have hμ : quotientLift c s3 ∉ Q := fun h => hs3 ((hrepQ s3).1 h)
    have res : ∀ (f s : c.A), s ∉ q → (∃ μ', μ' ∉ Q ∧ μ' * quotientLift c f ∈ I) →
        ∃ d ∈ localizationAt c.A q, (f : K) / (s : K) = d * ((c.xA i : c.A) : K) := by
      rintro f s hs ⟨μ', hμ', hf⟩
      obtain ⟨m', hm'Q, y, hmy⟩ := hμQ μ'
      have hm' : m' ∉ q := fun h => hμ' (hm'Q.2 h)
      have hr : quotientLift c (m' * f) ∈ I := by
        have h1 : quotientLift c (m' * f) - (μ' - c.C.monomial ^ 1 * y) * quotientLift c f ∈ Ideal.span {c.C.definingEquation p} := by
          rw [← Ideal.Quotient.eq, map_mul, mk_quotientLift, map_mul, mk_quotientLift, map_sub, ← hmy]; ring
        have h2 : quotientLift c (m' * f) = (quotientLift c (m' * f) - (μ' - c.C.monomial ^ 1 * y) * quotientLift c f) + μ' * quotientLift c f -
            c.C.monomial * (y * quotientLift c f) := by ring
        rw [h2]
        exact sub_mem (add_mem (hFI h1) hf) (Ideal.mul_mem_right _ _ (monomial_mem_span_p_coord c hα))
      obtain ⟨h, hh⟩ := (exists_eq_coordinate_mul_iff c hα _).2 hr
      have n4 := coe_ne_zero_of_not_mem hm'
      have n5 := coe_ne_zero_of_not_mem hs
      refine ⟨(h : K) / ((m' * s : c.A) : K),
        (mem_localizationAt hq).2 ⟨h, m' * s, fun hm'' => (hq.mem_or_mem hm'').elim hm' hs, rfl⟩, ?_⟩
      have hK' := congrArg (fun z : c.A => (z : K)) hh
      simp only [Subalgebra.coe_mul] at hK' ⊢
      field_simp
      linear_combination hK'
    rcases Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_not_mem_mul_mem_span_or_of_mul_mul_mem p hRL hIL c.C Q i hpQ htQ hμ hm with h1 | h1
    · exact Or.inl (res a0 s1 hs1 h1)
    · exact Or.inr (res b0 s2 hs2 h1)
  · left
    exact isUnitIn_localizationAt hxq

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
