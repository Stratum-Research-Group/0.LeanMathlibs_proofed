import Foliation.Curves.GlobalStep.HeightOneValuationExtension
import Foliation.Curves.GlobalStep.StandardValuationFacts

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Polynomial

universe u

section

theorem withTopInt_nsmul_pos_iff {e : ℕ} (he : 0 < e) (a : WithTop ℤ) : 0 < e • a ↔ 0 < a := by
  induction a using WithTop.recTopCoe with
  | top => rw [nsmul_top_of_pos he]
  | coe a =>
    rw [nsmul_intCast_eq_mul]
    constructor
    · intro h; have : (0 : ℤ) < e * a := by exact_mod_cast h
      have he' : (0 : ℤ) < e := by exact_mod_cast he
      exact_mod_cast (pos_of_mul_pos_right this he'.le)
    · intro h; have : (0 : ℤ) < a := by exact_mod_cast h
      have he' : (0 : ℤ) < e := by exact_mod_cast he
      exact_mod_cast (mul_pos he' this)

theorem withTopInt_nsmul_nonneg_iff {e : ℕ} (he : 0 < e) (a : WithTop ℤ) : 0 ≤ e • a ↔ 0 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => rw [nsmul_top_of_pos he]
  | coe a =>
    rw [nsmul_intCast_eq_mul]
    constructor
    · intro h; have : (0 : ℤ) ≤ e * a := by exact_mod_cast h
      have he' : (0 : ℤ) < e := by exact_mod_cast he
      exact_mod_cast (nonneg_of_mul_nonneg_right this he')
    · intro h; have : (0 : ℤ) ≤ a := by exact_mod_cast h
      have he' : (0 : ℤ) ≤ e := by exact_mod_cast he.le
      exact_mod_cast (mul_nonneg he' this)

end

theorem exists_divisorial_extension_centred_on_normalisation : DivisorialValuationExtends.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ μ hdiv
  obtain ⟨hk, hsurj, A, hfg, hic, hfrac, P, hP, hP1, hO⟩ := hdiv
  haveI := hP
  have hIP := perfectBaseField_of_charZero' k
  haveI hAfr : IsFractionRing A K := Localizations.isFractionRing_of_spansFractionField hfrac
  have hAc : IsAffineChart A := ⟨hfg, hfrac, fun x hx => by
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx; exact y.2⟩
  have hOμ : ∀ x, x ∈ localizationAt A P ↔ 0 ≤ μ x := by
    intro x; rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hP, ← hO]; rfl
  have hν : IsNormalizedValuationOf μ (localizationAt A P : Set K) := ⟨by ext x; exact (hOμ x).symm, hsurj⟩
  obtain ⟨μ', e, he, hres, hA'⟩ := exists_extension_heightOne_prime_normalisation (L := L) A hAc P hP1 μ hν
  let A'' : Subalgebra k L := (integralClosure A L).restrictScalars k
  obtain ⟨hA''c, P'', hP'', hP''1, hP''mem, hμ'⟩ := hA' A'' rfl
  haveI := hP''
  have hO' : ∀ x, x ∈ localizationAt A'' P'' ↔ 0 ≤ μ' x := by
    intro x; rw [← SetLike.mem_coe, ← hμ'.1]; rfl
  refine ⟨e, μ', he, ⟨fun c hc => ?_, hμ'.2, A'', hA''c.1, (Localizations.isNoetherian_isNormal_finiteType_of_isChart hA''c).2.2.1, hA''c.2.1, P'', hP'',
    hP''1, ?_⟩, hres, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k K L, hres, hk c hc, smul_zero]
  · rw [hμ'.1, localizationSet_eq_localizationAt hP'']

  intro R hR Ot hOt
  have hmemOt : ∀ y : L, y ∈ Ot ↔ ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ R) ∧
      p.eval₂ (algebraMap K L) y = 0 := fun y => by rw [← SetLike.mem_coe, hOt]; rfl
  have hRμ : ∀ r ∈ R, 0 ≤ μ r := fun r hr => (hR r hr).1

  have hO'pt : IsPoint (localizationAt A'' P'') := ⟨A'', hA''c, P'', hP'', rfl⟩
  obtain ⟨-, hO'norm, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hO'pt

  have hOtO' : ∀ y ∈ Ot, 0 ≤ μ' y := by
    intro y hy
    obtain ⟨p, hpm, hpc, hpy⟩ := (hmemOt y).1 hy
    have hlift : p.map (algebraMap K L) ∈ Polynomial.lifts (localizationAt A'' P'').val.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      rw [Polynomial.coeff_map]
      refine ⟨⟨algebraMap K L (p.coeff j), (hO' _).2 ?_⟩, rfl⟩
      rw [hres]; exact (withTopInt_nsmul_nonneg_iff he _).2 (hRμ _ (hpc j))
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hpm.map _)
    have hint : IsIntegral (localizationAt A'' P'') y := ⟨q, hqm, by
      show Polynomial.eval₂ (localizationAt A'' P'').val.toRingHom y q = 0
      rw [← Polynomial.eval_map, hq, Polynomial.eval_map, hpy]⟩
    exact (hO' y).1 (hO'norm y hint)

  let M : Ideal Ot :=
    { carrier := {y | 0 < μ' (y : L)}
      add_mem' := fun {a b} ha hb => lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add μ' _ _)
      zero_mem' := by show 0 < μ' ((0 : Ot) : L); rw [Subalgebra.coe_zero, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
      smul_mem' := fun c {y} hy => by
        show 0 < μ' ((c * y : Ot) : L)
        rw [Subalgebra.coe_mul, AddValuation.map_mul]
        exact lt_of_lt_of_le hy (le_add_of_nonneg_left (hOtO' _ c.2)) }
  have hMmem : ∀ y : Ot, y ∈ M ↔ 0 < μ' (y : L) := fun y => Iff.rfl
  have hMprime : M.IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · intro h
      have : (1 : Ot) ∈ M := by rw [h]; trivial
      rw [hMmem, Subalgebra.coe_one, AddValuation.map_one] at this
      exact lt_irrefl _ this
    · rw [hMmem, Subalgebra.coe_mul, AddValuation.map_mul] at hab
      by_contra hne
      push Not at hne
      obtain ⟨ha, hb⟩ := hne
      rw [hMmem, not_lt] at ha hb
      have ha0 := le_antisymm ha (hOtO' _ a.2)
      have hb0 := le_antisymm hb (hOtO' _ b.2)
      rw [ha0, hb0, add_zero] at hab
      exact lt_irrefl _ hab

  have hRin : ∀ r ∈ R, algebraMap K L r ∈ Ot := by
    intro r hr
    refine (hmemOt _).2 ⟨X - C r, monic_X_sub_C r, fun j => ?_, by simp⟩
    rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> simp_all [R.one_mem, R.zero_mem, R.neg_mem]
  let ψ : R →+* Ot := ((algebraMap K L).comp R.val.toRingHom).codRestrict Ot (fun r => hRin r r.2)
  have hψ : ∀ r : R, (ψ r : L) = algebraMap K L r := fun r => rfl
  have hψint : ψ.IsIntegral := by
    intro y
    obtain ⟨p, hpm, hpc, hpy⟩ := (hmemOt y).1 y.2
    have hlift : p ∈ Polynomial.lifts R.val.toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j; exact ⟨⟨_, hpc j⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hpm
    refine ⟨q, hqm, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ q ψ Ot.val.toRingHom y
    rw [show Ot.val.toRingHom.comp ψ = (algebraMap K L).comp R.val.toRingHom from RingHom.ext (fun r => rfl),
      ← Polynomial.eval₂_map, hq] at h1
    rw [Subalgebra.coe_zero]
    exact h1.trans hpy
  have hcomap : (M.comap ψ).IsMaximal := by
    have hiff : ∀ r : R, r ∈ M.comap ψ ↔ IsNonunitIn (R : Set K) (r : K) := by
      intro r
      rw [Ideal.mem_comap, hMmem, hψ, hres, withTopInt_nsmul_pos_iff he]
      exact (hR r r.2).2
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
    · rcases (hiff 1).1 h with h1 | h1
      · exact one_ne_zero h1
      · exact h1 (by simp)
    · have hx' : ¬ IsNonunitIn (R : Set K) (x : K) := fun h => hx ((hiff x).2 h)
      unfold IsNonunitIn at hx'; push Not at hx'
      obtain ⟨hx0, hxi⟩ := hx'
      have : (1 : R) = (⟨_, hxi⟩ : R) * x := Subtype.ext (by simp [inv_mul_cancel₀ hx0])
      rw [this]; exact J.mul_mem_left _ hxJ
  have hMmax : M.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' ψ hψint M hcomap

  have hloc0 : ∀ x ∈ localizationAt Ot M, ∃ a b : Ot, b ∉ M ∧ x = (a : L) / b ∧ μ' x = μ' (a : L) := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff_exists_div hMprime _).1 hx
    have hb0 : μ' (b : L) = 0 := le_antisymm (not_lt.1 hb) (hOtO' _ b.2)
    have hbne := coe_ne_zero_of_not_mem_prime hb
    refine ⟨a, b, hb, rfl, ?_⟩
    have e1 : (a : L) / b * b = a := div_mul_cancel₀ _ hbne
    have := congrArg μ' e1
    rw [AddValuation.map_mul, hb0, add_zero] at this
    exact this
  have hdom : ValuationDominates μ' ((localizationAt Ot M : Subalgebra k L) : Set L) := by
    intro x hx
    obtain ⟨a, b, hb, hxab, hxa⟩ := hloc0 x hx
    have hx0 : 0 ≤ μ' x := by rw [hxa]; exact hOtO' _ a.2
    refine ⟨hx0, ⟨fun hpos => ?_, fun hnu => ?_⟩⟩
    · by_contra hnu
      unfold IsNonunitIn at hnu; push Not at hnu
      obtain ⟨hne, hinv⟩ := hnu
      obtain ⟨a', b', hb', -, hxa'⟩ := hloc0 _ hinv
      have h1 : 0 ≤ μ' x⁻¹ := by rw [hxa']; exact hOtO' _ a'.2
      obtain ⟨n, hn, hni⟩ := addValuation_inv_eq_neg μ' hne
      rw [hn] at hpos; rw [hni] at h1
      have : (0 : ℤ) < n := by exact_mod_cast hpos
      have : (0 : ℤ) ≤ -n := by exact_mod_cast h1
      omega
    · by_contra hle
      have hx00 : μ' x = 0 := le_antisymm (not_lt.1 hle) hx0
      rcases hnu with h | h
      · rw [h, AddValuation.map_zero] at hx00; exact WithTop.top_ne_coe hx00
      · apply h
        have ha : a ∉ M := by rw [hMmem, ← hxa, hx00]; exact lt_irrefl 0
        rw [SetLike.mem_coe, mem_localizationAt_iff_exists_div hMprime]
        refine ⟨b, a, ha, ?_⟩
        rw [hxab, inv_div]
  refine ⟨M, hMmax, hdom, fun hRO => ?_⟩
  ext y
  constructor
  · intro hy
    have hyO : y ∈ localizationAt A'' P'' := (hO' y).2 hy
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff_exists_div hP'' _).1 hyO
    have hA''Ot : ∀ z : A'', (z : L) ∈ Ot := by
      intro z
      obtain ⟨q, hqm, hqz⟩ := (z.2 : IsIntegral A (z : L))
      refine (hmemOt _).2 ⟨q.map (algebraMap A K), hqm.map _, fun j => ?_, ?_⟩
      · rw [Polynomial.coeff_map]
        have : algebraMap A K (q.coeff j) ∈ ({f | 0 ≤ μ f} : Set K) := (hOμ _).1 (le_localizationAt A P (q.coeff j).2)
        rw [hRO] at this; exact this
      · rw [Polynomial.eval₂_map]; exact hqz
    have hbM : (⟨b, hA''Ot b⟩ : Ot) ∉ M := by
      rw [hMmem, ← (hP''mem b)]; exact hb
    rw [SetLike.mem_coe, mem_localizationAt_iff_exists_div hMprime]
    exact ⟨⟨a, hA''Ot a⟩, ⟨b, hA''Ot b⟩, hbM, rfl⟩
  · intro hy
    exact (hdom y hy).1

end Foliation.Curves.GlobalStep
