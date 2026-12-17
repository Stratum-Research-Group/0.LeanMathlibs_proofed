import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.FineHasseDivision

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem fineHasseTransport_lam_mul_ne_one (y : S.K') (hy : IsIntegral (PowerSeries S.k) y) :
    algebraMap (PowerSeries S.k) S.K' PowerSeries.X * y ≠ 1 := by
  intro h
  set x : LaurentSeries S.k := algebraMap (PowerSeries S.k) (LaurentSeries S.k) PowerSeries.X
  have hx0 : x ≠ 0 := by
    intro hx
    have := (IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k))
      (hx.trans (map_zero _).symm)
    exact PowerSeries.X_ne_zero this
  have hxy : algebraMap (LaurentSeries S.k) S.K' x * y = 1 := by
    rw [← IsScalarTower.algebraMap_apply]
    exact h
  have hy' : y = algebraMap (LaurentSeries S.k) S.K' x⁻¹ := by
    rw [map_inv₀]
    exact (eq_inv_of_mul_eq_one_right hxy)
  have hz : IsIntegral (PowerSeries S.k) x⁻¹ := by
    rw [hy'] at hy
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (PowerSeries S.k) (LaurentSeries S.k) S.K')
      (algebraMap (LaurentSeries S.k) S.K').injective).1 hy
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
  have hXa : PowerSeries.X * a = 1 := by
    apply IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k)
    rw [map_mul, ha, map_one]
    exact mul_inv_cancel₀ hx0
  have := congrArg PowerSeries.constantCoeff hXa
  simp at this

abbrev fineHasseTransport_Oint : Subalgebra (PowerSeries S.k) S.K' :=
  integralClosure (PowerSeries S.k) S.K'

theorem fineHasseTransport_exists_pow_eq {c : S.K'} (hc : IsIntegral (PowerSeries S.k) c)
    (hcu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → c * y ≠ 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ v : S.K', IsIntegral (PowerSeries S.k) v ∧
      c ^ N = algebraMap (PowerSeries S.k) S.K' PowerSeries.X * v := by
  classical
  have := S.integralClosure_isDiscreteValuationRing.1
  set O' := S.fineHasseTransport_Oint
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  let c' : O' := ⟨c, hc⟩
  let l' : O' := algebraMap (PowerSeries S.k) O' PowerSeries.X
  have hinj : Function.Injective (algebraMap (PowerSeries S.k) S.K') := by
    rw [IsScalarTower.algebraMap_eq (PowerSeries S.k) (LaurentSeries S.k) S.K']
    exact (algebraMap (LaurentSeries S.k) S.K').injective.comp
      (IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k))
  have hl0 : l' ≠ 0 := by
    intro h0
    have : (algebraMap (PowerSeries S.k) S.K' PowerSeries.X) = 0 := by
      have := congrArg (fun z : O' => (z : S.K')) h0
      simpa [l'] using this
    exact PowerSeries.X_ne_zero (hinj (this.trans (map_zero _).symm))
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  have hc' : c' ∈ IsLocalRing.maximalIdeal O' := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    apply hcu (((w⁻¹ : O'ˣ) : O') : S.K') ((mem_integralClosure_iff _ _).1 ((w⁻¹ : O'ˣ) : O').2)
    have h2 : ((w : O') : S.K') * (((w⁻¹ : O'ˣ) : O') : S.K') = 1 := by
      rw [← MulMemClass.coe_mul, w.mul_inv, OneMemClass.coe_one]
    rw [hw] at h2
    exact h2
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ] at hc'
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hc'
  set ui : O' := ((u⁻¹ : O'ˣ) : O') with hui
  refine ⟨m + 1, by omega, ((ui * ϖ * b ^ (m + 1) : O') : S.K'),
    (mem_integralClosure_iff _ _).1 (ui * ϖ * b ^ (m + 1) : O').2, ?_⟩
  have key : c' ^ (m + 1) = l' * (ui * ϖ * b ^ (m + 1)) := by
    rw [hu, ← hb]
    have : (u : O') * ui = 1 := u.mul_inv
    calc (b * ϖ) ^ (m + 1) = ((u : O') * ui) * (ϖ ^ m * (ϖ * b ^ (m + 1))) := by
          rw [this]; ring
      _ = ↑u * ϖ ^ m * (ui * ϖ * b ^ (m + 1)) := by ring
  have := congrArg (fun z : O' => (z : S.K')) key
  simpa [c', l'] using this

theorem fineHasseTransport_mem_maximalIdeal_iff (z : S.fineHasseTransport_Oint) :
    z ∈ @IsLocalRing.maximalIdeal _ _
      (@IsDiscreteValuationRing.toIsLocalRing _ _ _ S.integralClosure_isDiscreteValuationRing.1) ↔
      ∀ y : S.K', IsIntegral (PowerSeries S.k) y → (z : S.K') * y ≠ 1 := by
  have := S.integralClosure_isDiscreteValuationRing.1
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hz y hy hzy
    apply hz
    have h1 : z * ⟨y, (mem_integralClosure_iff _ _).2 hy⟩ = 1 := Subtype.ext (by simpa using hzy)
    exact ⟨⟨z, ⟨y, (mem_integralClosure_iff _ _).2 hy⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · rintro hz ⟨w, hw⟩
    apply hz (((w⁻¹ : S.fineHasseTransport_Ointˣ) : S.fineHasseTransport_Oint) : S.K')
      ((mem_integralClosure_iff _ _).1 ((w⁻¹ : S.fineHasseTransport_Ointˣ) : S.fineHasseTransport_Oint).2)
    have h2 : ((w : S.fineHasseTransport_Oint) : S.K') *
        (((w⁻¹ : S.fineHasseTransport_Ointˣ) : S.fineHasseTransport_Oint) : S.K') = 1 := by
      rw [← MulMemClass.coe_mul, w.mul_inv, OneMemClass.coe_one]
    rw [hw] at h2
    exact h2

theorem fineHasseTransport_ev_mul_ne_one {g : S.Lam}
    (hg : PowerSeries.constantCoeff (constantCoeff g) = 0) (y : S.K')
    (hy : IsIntegral (PowerSeries S.k) y) : S.ev g * y ≠ 1 := by
  classical
  have hO := S.integralClosure_isDiscreteValuationRing.1
  have hexp := S.io_isExpansion
  let evR : S.Lam →+* S.K' := constantCoeff.comp S.io
  have hevR : ∀ h, S.ev h = evR h := fun h => rfl
  have hint : ∀ h : S.Lam, IsIntegral (PowerSeries S.k) (S.ev h) := fun h => by
    have := hexp.isIntegral_coeff h 0
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hC : ∀ a, evR (C a) = algebraMap (PowerSeries S.k) S.K' a := fun a => by
    simp [evR, hexp.apply_C]
  have hXl : ∀ l, evR (X l) = S.xi l := fun l => by
    simp [evR, hexp.apply_X]
  have hbox : FineHasseDivision.boxPart (fun _ => 1) Finset.univ g = C (constantCoeff g) := by
    refine MvPowerSeries.ext fun e => ?_
    rw [FineHasseDivision.coeff_boxPart, coeff_C]
    by_cases he : e = 0
    · subst he
      simp [coeff_zero_eq_constantCoeff_apply]
    · rw [if_neg he, if_neg]
      intro hall
      apply he
      ext l
      have := hall l (Finset.mem_univ l)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  have hmem := FineHasseDivision.sub_boxPart_mem (fun _ => 1) Finset.univ g
  rw [hbox] at hmem
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  obtain ⟨a', ha'⟩ := PowerSeries.X_dvd_iff.2 hg
  have hev : S.ev g = algebraMap (PowerSeries S.k) S.K' PowerSeries.X *
      algebraMap (PowerSeries S.k) S.K' a' + ∑ l, S.ev (b l) * S.xi l := by
    have hg' : g = C (PowerSeries.X * a') + ∑ l, b l * X l ^ 1 := by
      rw [hb, ← ha']
      ring
    rw [hevR, hg', map_add, map_sum, hC, map_mul]
    simp only [map_mul, pow_one, hXl, hevR]
  set O' := S.fineHasseTransport_Oint
  let lam' : O' := ⟨algebraMap (PowerSeries S.k) S.K' PowerSeries.X, isIntegral_algebraMap⟩
  let a'' : O' := ⟨algebraMap (PowerSeries S.k) S.K' a', isIntegral_algebraMap⟩
  let xi' : Fin n → O' := fun l => ⟨S.xi l, S.xi_isIntegral l⟩
  let b' : Fin n → O' := fun l => ⟨S.ev (b l), hint (b l)⟩
  let g' : O' := ⟨S.ev g, hint g⟩
  have hg'eq : g' = lam' * a'' + ∑ l, b' l * xi' l := by
    apply Subtype.ext
    simp only [g', lam', a'', b', xi', hev, AddMemClass.coe_add, MulMemClass.coe_mul,
      AddSubmonoidClass.coe_finsetSum]
  have hlam : lam' ∈ IsLocalRing.maximalIdeal O' :=
    (S.fineHasseTransport_mem_maximalIdeal_iff lam').2 (S.fineHasseTransport_lam_mul_ne_one)
  have hxi : ∀ l, xi' l ∈ IsLocalRing.maximalIdeal O' := fun l =>
    (S.fineHasseTransport_mem_maximalIdeal_iff (xi' l)).2 (S.xi_nonunit l)
  have hgm : g' ∈ IsLocalRing.maximalIdeal O' := by
    rw [hg'eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hlam)
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hxi l))
  exact (S.fineHasseTransport_mem_maximalIdeal_iff g').1 hgm y hy

theorem fineHasseTransport_exists_dist {c : S.K'} (hc : IsIntegral (PowerSeries S.k) c)
    (hcu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → c * y ≠ 1) :
    ∃ P : Polynomial (PowerSeries S.k), P.Monic ∧
      (∀ j, j < P.natDegree → PowerSeries.constantCoeff (P.coeff j) = 0) ∧
      Polynomial.aeval c P = 0 := by
  classical
  obtain ⟨N, hN, v, hv, hcv⟩ := S.fineHasseTransport_exists_pow_eq hc hcu
  obtain ⟨Q, hQm, hQ⟩ := hv
  set r := Q.natDegree with hr
  set L := algebraMap (PowerSeries S.k) S.K' PowerSeries.X with hL
  let P : Polynomial (PowerSeries S.k) := Polynomial.X ^ (N * r) +
    ∑ j ∈ Finset.range r,
      Polynomial.C (Q.coeff j * PowerSeries.X ^ (r - j)) * Polynomial.X ^ (N * j)
  have hcoeff : ∀ m, P.coeff m = (if m = N * r then 1 else 0) +
      ∑ j ∈ Finset.range r,
        (if m = N * j then Q.coeff j * PowerSeries.X ^ (r - j) else 0) := by
    intro m
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
  have hlt : ∀ j, j < r → N * j < N * r := fun j hj => Nat.mul_lt_mul_of_pos_left hj (by omega)
  have hhigh : ∀ m, N * r < m → P.coeff m = 0 := by
    intro m hm
    rw [hcoeff, if_neg (by omega), zero_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_neg]
    have := hlt j hj
    omega
  have htop : P.coeff (N * r) = 1 := by
    rw [hcoeff, if_pos rfl, Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    rw [if_neg]
    have := hlt j hj
    omega
  have hdeg : P.natDegree = N * r := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      exact hhigh m (by exact_mod_cast hm)
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero)
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]
  · intro m hm
    rw [hdeg] at hm
    rw [hcoeff, if_neg hm.ne, zero_add, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    split_ifs
    · rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero]
    · exact map_zero _
  · have hQ' : Polynomial.eval₂ (algebraMap (PowerSeries S.k) S.K') v Q = 0 := hQ
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hr, hQm.coeff_natDegree,
      map_one, one_mul] at hQ'
    have hterm : ∀ j ∈ Finset.range r,
        Polynomial.aeval c (Polynomial.C (Q.coeff j * PowerSeries.X ^ (r - j)) *
          Polynomial.X ^ (N * j)) =
          L ^ r * (algebraMap (PowerSeries S.k) S.K' (Q.coeff j) * v ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, pow_mul, hcv, map_mul,
        map_pow, mul_pow, ← hL]
      have : L ^ r = L ^ (r - j) * L ^ j := by
        rw [← pow_add]
        congr 1
        omega
      rw [this]
      ring
    simp only [P, map_add, map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, map_pow, Polynomial.aeval_X, pow_mul, hcv,
      mul_pow, ← mul_add, add_comm, hQ', mul_zero]

end Setting

end LimitLemma

end LargeCharacteristic

end
