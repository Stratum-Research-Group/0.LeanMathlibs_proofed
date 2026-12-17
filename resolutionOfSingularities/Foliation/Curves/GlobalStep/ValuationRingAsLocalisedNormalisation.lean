import Foliation.Curves.GlobalStep.CentreOfExtendedValuation
import Foliation.Curves.GlobalStep.DivisorialValuationExtension
import Foliation.Curves.GlobalStep.RatioAlgebraAndDerivation

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section

section gen
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def valuationSubalgebraOfNonnegOnScalars (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, 0 ≤ μ (algebraMap k L c)) : Subalgebra k L where
  carrier := {x | 0 ≤ μ x}
  mul_mem' := fun {a b} ha hb => by
    show 0 ≤ μ (a * b); rw [AddValuation.map_mul]; exact add_nonneg ha hb
  one_mem' := by show 0 ≤ μ 1; rw [AddValuation.map_one]
  add_mem' := fun {a b} ha hb => le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
  zero_mem' := by show 0 ≤ μ 0; rw [AddValuation.map_zero]; exact le_top
  algebraMap_mem' := hk

theorem mem_valuationSubalgebraOfNonnegOnScalars (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, 0 ≤ μ (algebraMap k L c)) (x : L) :
    x ∈ valuationSubalgebraOfNonnegOnScalars μ hk ↔ 0 ≤ μ x := Iff.rfl

theorem valuationSubalgebraOfNonnegOnScalars_isValuationSubalgebra (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, 0 ≤ μ (algebraMap k L c)) :
    IsValuationSubalgebra (valuationSubalgebraOfNonnegOnScalars μ hk) := by
  intro x
  by_cases hx : x = 0
  · left; rw [hx]; exact Subalgebra.zero_mem _
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ hx
  rcases le_total 0 a with h | h
  · left; show 0 ≤ μ x; rw [ha]; exact_mod_cast h
  · right; show 0 ≤ μ x⁻¹; rw [AddValuation.map_inv, ha, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
    exact_mod_cast (show (0 : ℤ) ≤ -a by omega)

theorem valuation_nonneg_of_isIntegral' [Desingularization.PerfectBaseField k] (μ : AddValuation L (WithTop ℤ)) (hk : ∀ c : k, 0 ≤ μ (algebraMap k L c))
    {B : Subalgebra k L} (hB : ∀ b ∈ B, 0 ≤ μ b) {x : L} (hx : IsIntegral B x) : 0 ≤ μ x :=
  ((Localizations.isIntegral_iff_forall_isValuationSubalgebra k).1 hx) (valuationSubalgebraOfNonnegOnScalars μ hk) (valuationSubalgebraOfNonnegOnScalars_isValuationSubalgebra μ hk) (fun b hb => hB b hb)

end gen

section final
variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L]

theorem valuationRing_eq_localizationAt_normalisation_of_ratioAlgebra (B : Subalgebra k K) (hB : IsAffineChart B) (p : Ideal B) [hp : p.IsPrime] (hp1 : p.height = 1)
    (ν : AddValuation K (WithTop ℤ)) (hν : IsNormalizedValuationOf ν (localizationAt B p : Set K))
    (μ : AddValuation L (WithTop ℤ)) (n : ℕ) (hn : 0 < n) (hres : ∀ x : K, μ (algebraMap K L x) = n • ν x)
    (hsurj : ∀ z : ℤ, ∃ f : L, μ f = z)
    (Bq : Subalgebra k L) (hBqFG : Bq.FG) (hBqFrac : ∀ x : L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ x = a / b)
    (hBqμ : ∀ y ∈ Bq, 0 ≤ μ y)
    (hchase : ∀ ξ : Subalgebra k L, IsNormal ξ → (∀ y ∈ ξ, 0 ≤ μ y) → (∀ y ∈ ξ, μ y = 0 → y⁻¹ ∈ ξ) → Bq ≤ ξ →
      ∀ b ∈ B, algebraMap K L b ∈ ξ)
    (A'' : Subalgebra k L) (hA'' : (A'' : Set L) = {x | IsIntegral Bq x}) :
    ∃ P : Ideal A'', P.IsPrime ∧ P.height = 1 ∧ (∀ a : A'', a ∈ P ↔ 0 < μ (a : L)) ∧
      IsNormalizedValuationOf μ (localizationSet k A'' P) := by
  have hIP : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero' k

  have hνB : ∀ b ∈ B, 0 ≤ ν b := fun b hb => (mem_iff_val_nonneg hν b).1 (le_localizationAt B p hb)
  have hk : ∀ c : k, 0 ≤ μ (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, hres]
    exact nsmul_nonneg (hνB _ (Subalgebra.algebraMap_mem B c)) n

  have hmemA'' : ∀ x, x ∈ A'' ↔ IsIntegral Bq x := fun x => by rw [← SetLike.mem_coe, hA'']; rfl
  have hA''O : ∀ z : A'', 0 ≤ μ (z : L) := fun z => valuation_nonneg_of_isIntegral' μ hk hBqμ ((hmemA'' _).1 z.2)
  set P := posValueIdeal' A'' μ hA''O with hPdef
  have hP : P.IsPrime := posValueIdeal'_isPrime A'' μ hA''O
  have hPmem : ∀ a : A'', a ∈ P ↔ 0 < μ (a : L) := fun a => Iff.rfl
  have hA''c : IsAffineChart A'' := by
    have h := ((ChartProperties.normalizationFinite k) hBqFG hBqFrac).1
    have heq : normalization Bq = A'' := SetLike.ext (fun x => by rw [mem_normalize_iff_isIntegral, hmemA''])
    rwa [heq] at h
  obtain ⟨-, hξN, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint (⟨A'', hA''c, P, hP, rfl⟩ : IsPoint (localizationAt A'' P))
  have hξO : ∀ y ∈ localizationAt A'' P, 0 ≤ μ y := by
    intro y hy
    obtain ⟨a, b, hb', rfl⟩ := (mem_localizationAt_iff_exists_div hP _).1 hy
    have hb0 : μ (b : L) = 0 := le_antisymm (not_lt.1 hb') (hA''O b)
    have hbne := coe_ne_zero_of_not_mem_prime hb'
    have e1 : (a : L) / b * b = a := div_mul_cancel₀ _ hbne
    have := congrArg μ e1
    rw [AddValuation.map_mul, hb0, add_zero] at this
    rw [this]; exact hA''O a
  have hξU : ∀ y ∈ localizationAt A'' P, μ y = 0 → y⁻¹ ∈ localizationAt A'' P := fun y hy h0 =>
    inv_mem_localizationAt_of_valuation_eq_zero hP μ hPmem hA''O hy h0
  have hBqA'' : ∀ y ∈ Bq, y ∈ A'' := fun y hy => (hmemA'' y).2 (isIntegral_algebraMap (R := Bq) (A := L) (x := ⟨y, hy⟩))
  have hBqξ : Bq ≤ localizationAt A'' P := fun y hy => le_localizationAt A'' P (hBqA'' y hy)
  have hBξ := hchase (localizationAt A'' P) hξN hξO hξU hBqξ

  let bas := Module.finBasis K L
  have htop : IntermediateField.adjoin K (Set.range bas) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range bas) := by rw [bas.span_eq]; trivial
    have hle : Submodule.span K (Set.range bas) ≤
        (IntermediateField.adjoin K (Set.range bas)).toSubalgebra.toSubmodule :=
      Submodule.span_le.2 (fun y hy => IntermediateField.subset_adjoin K _ hy)
    exact hle hx
  let C'' : Subalgebra k L := (integralClosure B L).restrictScalars k
  have hC''e : (C'' : Set L) = {x | IsIntegral B x} := rfl
  have hC''c : IsAffineChart C'' := isChart_integralClosure_of_finite B hB (Set.range bas) (Set.finite_range _)
    (fun z _ => Algebra.IsAlgebraic.isAlgebraic z) htop C'' hC''e
  obtain ⟨hC''n, -, -, -⟩ := Localizations.isNoetherian_isNormal_finiteType_of_isChart hC''c
  have hBμ : ∀ b ∈ B, 0 ≤ μ (algebraMap K L b) := fun b hb => by rw [hres]; exact nsmul_nonneg (hνB b hb) n
  have hC''O : ∀ z : C'', 0 ≤ μ (z : L) := by
    intro z
    have hz : IsIntegral B (z : L) := z.2
    let B' : Subalgebra k L := Subalgebra.map (IsScalarTower.toAlgHom k K L) B
    have hB'μ : ∀ y ∈ B', 0 ≤ μ y := by
      rintro y ⟨b, hb, rfl⟩; exact hBμ b hb
    let φ : B →+* B' := (algebraMap K L).comp B.val.toRingHom |>.codRestrict B'
      (fun b => ⟨b, b.2, rfl⟩)
    have hz' : IsIntegral B' (z : L) :=
      IsIntegral.map_of_comp_eq φ (RingHom.id L) (RingHom.ext (fun r => rfl)) hz
    exact valuation_nonneg_of_isIntegral' μ hk hB'μ hz'
  set P1 := posValueIdeal' C'' μ hC''O with hP1def
  haveI hP1 : P1.IsPrime := posValueIdeal'_isPrime C'' μ hC''O
  have hP1mem : ∀ a : C'', a ∈ P1 ↔ 0 < μ (a : L) := fun a => Iff.rfl

  let φ : B →+* C'' := (algebraMap B L).codRestrict C'' (fun b => isIntegral_algebraMap)
  have hφ : ∀ b : B, (φ b : L) = algebraMap K L (b : K) := fun b => rfl
  letI : Algebra B C'' := φ.toAlgebra
  have hinj : Function.Injective φ := by
    intro a b h
    have := congrArg (fun x : C'' => (x : L)) h
    simp only [hφ] at this
    exact Subtype.ext ((algebraMap K L).injective this)
  let fC : C'' →ₐ[B] L := { (C''.val : C'' →+* L) with commutes' := fun a => rfl }
  have hint : Algebra.IsIntegral B C'' := ⟨fun b => by
    have hb : IsIntegral B (b : L) := b.2
    exact (isIntegral_algHom_iff fC Subtype.val_injective).1 hb⟩
  have hPp : P1.comap φ = p := by
    ext b
    show 0 < μ ((φ b : C'') : L) ↔ b ∈ p
    rw [hφ, hres, withTopInt_nsmul_pos_iff hn, mem_prime_iff_normalisedVal_pos hp hν b]
  have hp0 : p ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hp1
  haveI hfin : p.FiniteHeight := (Ideal.finiteHeight_iff p).2 (Or.inr (by rw [hp1]; simp))
  have hP10 : P1 ≠ ⊥ := by
    intro h; apply hp0; rw [← hPp, h]; exact Ideal.comap_bot_of_injective φ hinj
  have hP11 : P1.height = 1 := by
    have hle : P1.height ≤ 1 := by
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, Ideal.height_le_iff]
      intro q hq hqP
      by_cases hq0 : q = ⊥
      · rw [hq0, Ideal.height_bot]; norm_num
      · exfalso
        obtain ⟨x, hxP, hxq⟩ := SetLike.exists_of_lt hqP
        have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := B) hqP.le ⟨hxP, hxq⟩
          (Algebra.IsIntegral.isIntegral x)
        have hPp' : P1.under B = p := hPp
        rw [hPp'] at hlt
        obtain ⟨y, hyq, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
        have hc0 := Ideal.comap_ne_bot_of_integral_mem (R := B) hy0 hyq (Algebra.IsIntegral.isIntegral y)
        have : (q.comap (algebraMap B C'')).IsPrime := Ideal.IsPrime.comap _
        have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
        rw [hp1] at h2
        have h3 : (q.comap (algebraMap B C'')).height ≠ 0 := fun h => hc0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
        have h4 : (q.comap (algebraMap B C'')).height = 0 := by
          have : (q.comap (algebraMap B C'')).height < 1 := h2
          exact Order.lt_one_iff.1 this
        exact h3 h4
    have hne : P1.height ≠ 0 := fun h => hP10 (Ideal.height_eq_zero_iff_eq_bot.1 h)
    have hne_top : P1.height ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne_top
    rw [← hm] at hle hne ⊢
    have : m ≤ 1 := by exact_mod_cast hle
    have : m ≠ 0 := fun h => hne (by simp [h])
    have : m = 1 := by omega
    simp [this]

  haveI hDdvr := (isDVR_localizationAt_of_isChart_height_le_one hC''c P1 (le_of_eq hP11) hP10).1
  have hDfr : SpansFractionField (localizationAt C'' P1) := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hC''c.2.1 x
    exact ⟨a, le_localizationAt C'' P1 ha, b, le_localizationAt C'' P1 hb, hb0, rfl⟩
  have hDval : IsValuationSubalgebra (localizationAt C'' P1) := (ChartProperties.krullProperty k).val hDfr hDdvr

  have hOD : ∀ x : L, 0 ≤ μ x → x ∈ localizationAt C'' P1 := by
    intro x hx
    rcases hDval x with h | h
    · exact h
    · by_contra hxD
      obtain ⟨a, b, hb', hab⟩ := (mem_localizationAt_iff_exists_div hP1 _).1 h
      have hb0 : μ (b : L) = 0 := le_antisymm (not_lt.1 hb') (hC''O b)
      have hbne := coe_ne_zero_of_not_mem_prime hb'
      have hx0 : x ≠ 0 := by rintro rfl; exact hxD (Subalgebra.zero_mem _)
      have ha0 : (a : L) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hab; exact inv_ne_zero hx0 hab
      by_cases haP : a ∈ P1
      · have hapos : 0 < μ (a : L) := haP
        have e1 : x⁻¹ * b = a := by rw [hab]; field_simp
        have := congrArg μ e1
        rw [AddValuation.map_mul, hb0, add_zero, AddValuation.map_inv] at this
        obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero μ hx0
        rw [hc] at hx this
        rw [← this, ← WithTop.LinearOrderedAddCommGroup.coe_neg] at hapos
        have h1 : (0 : ℤ) < -c := by exact_mod_cast hapos
        have h2 : (0 : ℤ) ≤ c := by exact_mod_cast hx
        omega
      · apply hxD
        rw [mem_localizationAt_iff_exists_div hP1]
        refine ⟨b, a, haP, ?_⟩
        rw [← inv_div, ← hab, inv_inv]

  have hC''ξ : ∀ z ∈ C'', z ∈ localizationAt A'' P := by
    intro z hz
    let ψ : B →+* localizationAt A'' P := RingHom.codRestrict ((algebraMap K L).comp B.val.toRingHom)
      (localizationAt A'' P) (fun a => hBξ a a.2)
    exact mem_of_isIntegral_of_normal hξN ψ (fun r => rfl) hz
  have hDξ : localizationAt C'' P1 ≤ localizationAt A'' P := by
    intro y hy
    obtain ⟨a, b, hb', rfl⟩ := (mem_localizationAt_iff_exists_div hP1 _).1 hy
    have hbv : μ (b : L) = 0 := le_antisymm (not_lt.1 hb') (hC''O b)
    have hbi := hξU _ (hC''ξ b b.2) hbv
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (hC''ξ a a.2) hbi
  have heq : localizationAt A'' P = localizationAt C'' P1 :=
    le_antisymm (fun y hy => hOD y (hξO y hy)) hDξ
  have hOeq : ∀ x : L, x ∈ localizationAt A'' P ↔ 0 ≤ μ x :=
    fun x => ⟨hξO x, fun h => hDξ (hOD x h)⟩

  have hPh : P.height = 1 := by
    letI : Algebra A'' (localizationAt A'' P) := (Subalgebra.inclusion (le_localizationAt A'' P)).toRingHom.toAlgebra
    have hl := Localizations.isLocalizationAtPrime_localizationAt hP (le_localizationAt A'' P)
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt A'' P)
    letI : Algebra C'' (localizationAt C'' P1) := (Subalgebra.inclusion (le_localizationAt C'' P1)).toRingHom.toAlgebra
    have hl' := Localizations.isLocalizationAtPrime_localizationAt hP1 (le_localizationAt C'' P1)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P1 (localizationAt C'' P1)
    rw [hP11] at h2
    have h3 : ringKrullDim (localizationAt A'' P) = 1 := by rw [heq]; exact_mod_cast h2
    rw [h3] at h1
    exact_mod_cast h1.symm
  refine ⟨P, hP, hPh, hPmem, ?_⟩
  rw [localizationSet_eq_localizationAt hP]
  refine ⟨?_, hsurj⟩
  ext x; exact (hOeq x).symm

end final

end

end Foliation.Curves.GlobalStep
