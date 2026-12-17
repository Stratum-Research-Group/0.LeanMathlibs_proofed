import Foliation.Curves.GlobalStep.IntegralClosureOfChart
import Foliation.Curves.GlobalStep.NormalisedValuationOfDVR
import Foliation.Curves.GlobalStep.DivisorValuationFacts

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section

section loc
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_localizationAt_iff_exists_div {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) (x : K) :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = (a : K) / (b : K) := by
  rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hP]; rfl

theorem mem_prime_iff_normalisedVal_pos {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {μ : AddValuation K (WithTop ℤ)}
    (hμ : IsNormalizedValuationOf μ (localizationAt A P : Set K)) (a : A) : a ∈ P ↔ 0 < μ (a : K) := by
  rw [← not_iff_not, ← AwaySubalgebras.isUnitIn_localizationAt_iff hP a, not_lt]
  by_cases ha0 : (a : K) = 0
  · rw [ha0, AddValuation.map_zero]
    constructor
    · intro h; exact absurd rfl h.2.1
    · intro h; exact absurd h (by simp)
  · obtain ⟨n, hn, hinv⟩ := addValuation_inv_eq_neg μ ha0
    have h0 : (0 : ℤ) ≤ n := by
      have := (mem_iff_val_nonneg hμ _).1 (le_localizationAt A P a.2); rw [hn] at this; exact_mod_cast this
    rw [hn]
    constructor
    · rintro ⟨-, -, hi⟩
      have := (mem_iff_val_nonneg hμ _).1 hi
      rw [hinv] at this
      have : (0 : ℤ) ≤ -n := by exact_mod_cast this
      exact_mod_cast (show n ≤ 0 by omega)
    · intro hle
      refine ⟨le_localizationAt A P a.2, ha0, (mem_iff_val_nonneg hμ _).2 ?_⟩
      rw [hinv]
      have : n ≤ 0 := by exact_mod_cast hle
      exact_mod_cast (show (0 : ℤ) ≤ -n by omega)

theorem normalisedVal_eq_zero_of_not_mem_prime {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {μ : AddValuation K (WithTop ℤ)}
    (hμ : IsNormalizedValuationOf μ (localizationAt A P : Set K)) {a : A} (ha : a ∉ P) : μ (a : K) = 0 := by
  have h0 : 0 ≤ μ (a : K) := (mem_iff_val_nonneg hμ _).1 (le_localizationAt A P a.2)
  have h1 : ¬ 0 < μ (a : K) := fun h => ha ((mem_prime_iff_normalisedVal_pos hP hμ a).2 h)
  exact le_antisymm (not_lt.1 h1) h0

theorem coe_ne_zero_of_not_mem_prime {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 := by
  intro h; apply hb; rw [show b = 0 from Subtype.ext h]; exact P.zero_mem

end loc

section core
variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L]

theorem exists_extension_heightOne_prime_normalisation (B : Subalgebra k K) (hB : IsAffineChart B) (p : Ideal B) [hp : p.IsPrime] (hp1 : p.height = 1)
    (ν : AddValuation K (WithTop ℤ)) (hν : IsNormalizedValuationOf ν (localizationAt B p : Set K)) :
    ∃ (μ : AddValuation L (WithTop ℤ)) (n : ℕ), 0 < n ∧ (∀ f : K, μ (algebraMap K L f) = n • ν f) ∧
      ∀ A' : Subalgebra k L, (A' : Set L) = {x | IsIntegral B x} →
        IsAffineChart A' ∧ ∃ P : Ideal A', P.IsPrime ∧ P.height = 1 ∧ (∀ a : A', a ∈ P ↔ 0 < μ (a : L)) ∧
          IsNormalizedValuationOf μ (localizationAt A' P : Set L) := by
  have hIP := perfectBaseField_of_charZero' k
  let A0 : Subalgebra k L := (integralClosure B L).restrictScalars k
  have hA0 : (A0 : Set L) = {x | IsIntegral B x} := rfl

  let bas := Module.finBasis K L
  have htop : IntermediateField.adjoin K (Set.range bas) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range bas) := by rw [bas.span_eq]; trivial
    have hle : Submodule.span K (Set.range bas) ≤
        (IntermediateField.adjoin K (Set.range bas)).toSubalgebra.toSubmodule :=
      Submodule.span_le.2 (fun y hy => IntermediateField.subset_adjoin K _ hy)
    exact hle hx
  have hA0c : IsAffineChart A0 := isChart_integralClosure_of_finite B hB (Set.range bas) (Set.finite_range _)
    (fun z _ => Algebra.IsAlgebraic.isAlgebraic z) htop A0 hA0
  obtain ⟨hA0n, -, -, -⟩ := Localizations.isNoetherian_isNormal_finiteType_of_isChart hA0c

  let φ : B →+* A0 := (algebraMap B L).codRestrict A0 (fun b => isIntegral_algebraMap)
  have hφ : ∀ b : B, (φ b : L) = algebraMap K L (b : K) := fun b => rfl
  letI : Algebra B A0 := φ.toAlgebra
  have hinj : Function.Injective φ := by
    intro a b h
    have := congrArg (fun x : A0 => (x : L)) h
    simp only [hφ] at this
    exact Subtype.ext ((algebraMap K L).injective this)
  let f : A0 →ₐ[B] L := { (A0.val : A0 →+* L) with commutes' := fun a => rfl }
  have hint : Algebra.IsIntegral B A0 := ⟨fun b => by
    have hb : IsIntegral B (b : L) := b.2
    exact (isIntegral_algHom_iff f Subtype.val_injective).1 hb⟩
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal A0)
    (by show Ideal.comap φ ⊥ ≤ p; rw [Ideal.comap_bot_of_injective φ hinj]; exact bot_le)
  have hover : ∀ b : B, φ b ∈ P ↔ b ∈ p := by
    intro b; rw [← hPp]; rfl
  have hp0 : p ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hp1
  have hP0 : P ≠ ⊥ := by
    intro h; apply hp0; rw [← hPp, h]; exact Ideal.comap_bot_of_injective φ hinj
  have hP1 : P.height = 1 := by
    have hle : P.height ≤ 1 := by
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, Ideal.height_le_iff]
      intro q hq hqP
      by_cases hq0 : q = ⊥
      · rw [hq0, Ideal.height_bot]; norm_num
      · exfalso
        obtain ⟨x, hxP, hxq⟩ := SetLike.exists_of_lt hqP
        have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := B) hqP.le ⟨hxP, hxq⟩
          (Algebra.IsIntegral.isIntegral x)
        rw [hPp] at hlt
        obtain ⟨y, hyq, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
        have hc0 := Ideal.comap_ne_bot_of_integral_mem (R := B) hy0 hyq (Algebra.IsIntegral.isIntegral y)
        have : (q.comap (algebraMap B A0)).IsPrime := Ideal.IsPrime.comap _
        have hfin : p.FiniteHeight := (Ideal.finiteHeight_iff p).2 (Or.inr (by rw [hp1]; simp))
        have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
        rw [hp1] at h2
        have h3 : (q.comap (algebraMap B A0)).height ≠ 0 := fun h => hc0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
        have h4 : (q.comap (algebraMap B A0)).height = 0 := by
          have : (q.comap (algebraMap B A0)).height < 1 := h2
          exact Order.lt_one_iff.1 this
        exact h3 h4
    have hne : P.height ≠ 0 := fun h => hP0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
    have hne_top : P.height ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne_top
    rw [← hm] at hle hne ⊢
    have : m ≤ 1 := by exact_mod_cast hle
    have : m ≠ 0 := fun h => hne (by simp [h])
    have : m = 1 := by omega
    simp [this]

  haveI := (isDVR_localizationAt_of_isChart_height_le_one hA0c P (le_of_eq hP1) hP0).1
  have hfr : ∀ x : L, ∃ a ∈ localizationAt A0 P, ∃ b ∈ localizationAt A0 P, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0c.2.1 x
    exact ⟨a, le_localizationAt A0 P ha, b, le_localizationAt A0 P hb, hb0, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_isNormalizedValuationOf_of_isDVR (localizationAt A0 P) hfr

  have hval : ∀ x ∈ localizationAt B p, ∃ c : B, ν x = ν (c : K) ∧ μ (algebraMap K L x) = μ (φ c : L) := by
    intro x hx
    obtain ⟨c, d, hd, rfl⟩ := (mem_localizationAt_iff_exists_div hp _).1 hx
    have hd0 := coe_ne_zero_of_not_mem_prime hd
    have hνd := normalisedVal_eq_zero_of_not_mem_prime hp hν hd
    have hμd : μ (φ d : L) = 0 := normalisedVal_eq_zero_of_not_mem_prime hP hμ (P := P) (a := φ d) (by rwa [hover])
    have e1 : (c : K) / d * d = c := div_mul_cancel₀ _ hd0
    refine ⟨c, ?_, ?_⟩
    · have := congrArg ν e1; rw [AddValuation.map_mul, hνd, add_zero] at this; exact this
    · have := congrArg (fun z => μ (algebraMap K L z)) e1
      simp only [map_mul, AddValuation.map_mul] at this
      rw [← hφ d, hμd, add_zero, ← hφ c] at this
      exact this
  have hval0 : ∀ x ∈ localizationAt B p, ν x = 0 → μ (algebraMap K L x) = 0 := by
    intro x hx h0
    obtain ⟨c, hc1, hc2⟩ := hval x hx
    rw [hc2]
    have hcp : c ∉ p := by rw [mem_prime_iff_normalisedVal_pos hp hν, ← hc1, h0]; exact lt_irrefl 0
    exact normalisedVal_eq_zero_of_not_mem_prime hP hμ (a := φ c) (by rwa [hover])
  have hvalpos : ∀ x ∈ localizationAt B p, 0 < ν x → 0 < μ (algebraMap K L x) := by
    intro x hx h0
    obtain ⟨c, hc1, hc2⟩ := hval x hx
    rw [hc2]
    have hcp : c ∈ p := by rw [mem_prime_iff_normalisedVal_pos hp hν, ← hc1]; exact h0
    exact (mem_prime_iff_normalisedVal_pos hP hμ (φ c)).1 ((hover c).2 hcp)

  obtain ⟨π, hπ⟩ := hν.2 1
  have hπB : π ∈ localizationAt B p := (mem_iff_val_nonneg hν π).2 (by rw [hπ]; exact_mod_cast (show (0:ℤ) ≤ 1 by norm_num))
  have hπpos := hvalpos π hπB (by rw [hπ]; exact_mod_cast (show (0:ℤ) < 1 by norm_num))
  have hπ0 : π ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hπ; exact WithTop.top_ne_coe hπ
  obtain ⟨z, hz⟩ := exists_int_val_eq_of_ne_zero μ ((map_ne_zero (algebraMap K L)).2 hπ0)
  have hz0 : 0 < z := by rw [hz] at hπpos; exact_mod_cast hπpos
  refine ⟨μ, z.toNat, by omega, ?_, ?_⟩
  · intro g
    by_cases hg : g = 0
    · rw [hg, map_zero, AddValuation.map_zero, AddValuation.map_zero, nsmul_top_of_pos (by omega)]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hg
    set t := a.toNat
    set s := (-a).toNat
    have hts : (t : ℤ) - s = a := Int.toNat_sub_toNat_neg a
    let w : K := g * π ^ s / π ^ t
    have hπt : π ^ t ≠ 0 := pow_ne_zero _ hπ0
    have ew : g * π ^ s = w * π ^ t := by simp only [w]; field_simp
    have hw0 : w ≠ 0 := by simp only [w]; exact div_ne_zero (mul_ne_zero hg (pow_ne_zero _ hπ0)) hπt
    obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hw0
    have hνw : ν w = 0 := by
      have := congrArg ν ew
      rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, ha, hc, hπ,
        nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at this
      rw [hc]; exact_mod_cast (show c = 0 by linarith)
    have hwB : w ∈ localizationAt B p := (mem_iff_val_nonneg hν w).2 (by rw [hνw])
    have hμw := hval0 w hwB hνw
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero μ ((map_ne_zero (algebraMap K L)).2 hg)
    have := congrArg (fun y => μ (algebraMap K L y)) ew
    simp only [map_mul, map_pow, AddValuation.map_mul, AddValuation.map_pow] at this
    rw [hb, hz, hμw, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, zero_add, ← WithTop.coe_add, WithTop.coe_inj] at this
    rw [hb, ha, nsmul_intCast_eq_mul, WithTop.coe_inj, Int.toNat_of_nonneg hz0.le]
    rw [← hts]
    linarith
  · intro A' hA'
    obtain rfl : A' = A0 := SetLike.coe_injective (hA'.trans hA0.symm)
    exact ⟨hA0c, P, hP, hP1, mem_prime_iff_normalisedVal_pos hP hμ, hμ⟩

end core

end

end Foliation.Curves.GlobalStep
