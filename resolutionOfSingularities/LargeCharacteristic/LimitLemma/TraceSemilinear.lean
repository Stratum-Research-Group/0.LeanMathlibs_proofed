import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.SemilinearEstimate

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem semilinear_mem_idealL [Fact p.Prime] (hw : ∀ i, 0 < S.centre.w i) (e : ℕ)
    (Ps : S.Lam →+ S.Lam) (hPs : ∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) {a : ℝ}
    {g : S.Lam} (hg : g ∈ S.idealL a) :
    Ps g ∈ S.idealL ((a - ((p ^ e : ℕ) - 1 : ℝ) * ∑ i, S.centre.w i) / (p ^ e : ℕ)) :=
  S.semilinearExt_mem_idealL hw e Ps hPs hg

section SemilinearLiftHelpers

variable {k : Type*} [Field k]

private theorem semilinearLift_mem_pow_iff {σ : Type*} [Fintype σ] (g : MvPowerSeries σ k) (d : ℕ) :
    g ∈ seriesMaximalIdeal σ k ^ d ↔ ∀ e : σ →₀ ℕ, e.degree < d → coeff e g = 0 := by
  rw [← le_seriesOrder_iff_mem_pow]
  constructor
  · intro h e he
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) h)
  · intro h
    exact le_order (fun e he => h e (by exact_mod_cast he))

private theorem semilinearLift_constantCoeff {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (h : MvPowerSeries σ k) :
    constantCoeff (f h) = constantCoeff h := by
  by_contra hne
  set d := constantCoeff (f h) - constantCoeff h with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  set h' := h - C (constantCoeff h + d) with hh'
  have hu : IsUnit h' := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hh', map_sub, constantCoeff_C]
    simpa using hd0
  have hfu : IsUnit (f h') := hu.map f
  have hC : ∀ a, f (C a) = C a := fun a => by
    simpa [MvPowerSeries.algebraMap_apply] using f.commutes a
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hh', map_sub, hC, map_sub, constantCoeff_C] at hfu
  simp [hd] at hfu

private theorem semilinearLift_map_pow_le {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (N : ℕ) {h : MvPowerSeries σ k}
    (hh : h ∈ seriesMaximalIdeal σ k ^ N) : f h ∈ seriesMaximalIdeal τ k ^ N := by
  have hle : Ideal.map f (seriesMaximalIdeal σ k) ≤ seriesMaximalIdeal τ k := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, semilinearLift_constantCoeff]
    exact mem_seriesMaximalIdeal.1 hx
  have h2 : Ideal.map f (seriesMaximalIdeal σ k ^ N) ≤ seriesMaximalIdeal τ k ^ N := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hle N
  exact h2 (Ideal.mem_map_of_mem f hh)

private theorem semilinearLift_algHom_ext {σ τ : Type*} [Fintype σ] [Fintype τ]
    (f g : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (hfg : ∀ s, f (X s) = g (X s)) :
    f = g := by
  classical
  have hpoly : f.comp (MvPolynomial.coeToMvPowerSeries.algHom k) =
      g.comp (MvPolynomial.coeToMvPowerSeries.algHom k) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.coeToMvPowerSeries.algHom_apply,
      MvPolynomial.coe_X, Algebra.algebraMap_self, map_id]
    exact hfg s
  ext1 h
  rw [← sub_eq_zero]
  refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun N => ?_
  set P := MvPowerSeries.truncTotal N h
  have hP : h - (P : MvPowerSeries σ k) ∈ seriesMaximalIdeal σ k ^ N := by
    rw [semilinearLift_mem_pow_iff]
    intro e he
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ he, sub_self]
  have hPP : f (P : MvPowerSeries σ k) = g (P : MvPowerSeries σ k) := by
    have := congrArg (fun φ : MvPolynomial σ k →ₐ[k] MvPowerSeries τ k => φ P) hpoly
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using this
  have e1 : f h - g h = f (h - P) - g (h - P) := by
    rw [map_sub, map_sub, hPP]
    ring
  rw [e1]
  exact Ideal.sub_mem _ (semilinearLift_map_pow_le f N hP) (semilinearLift_map_pow_le g N hP)

end SemilinearLiftHelpers

private def semilinearLift_extract {τ R : Type*} [CommRing R] (q : ℕ) (c : τ →₀ ℕ) (L : R →+ R) :
    MvPowerSeries τ R →+ MvPowerSeries τ R where
  toFun g := fun ν => L (coeff (q • ν + c) g)
  map_zero' := by
    ext ν
    show L (coeff _ 0) = coeff ν 0
    simp
  map_add' g h := by
    ext ν
    show L (coeff _ (g + h)) = L (coeff _ g) + L (coeff _ h)
    rw [map_add, map_add]

private theorem semilinearLift_extract_coeff {τ R : Type*} [CommRing R] (q : ℕ) (c : τ →₀ ℕ) (L : R →+ R)
    (g : MvPowerSeries τ R) (ν : τ →₀ ℕ) :
    coeff ν (semilinearLift_extract q c L g) = L (coeff (q • ν + c) g) := rfl

private theorem semilinearLift_extract_pow_mul {τ R : Type*} [CommRing R] {p : ℕ} [ExpChar R p] (e : ℕ)
    (c : τ →₀ ℕ) (hc : ∀ i, c i < p ^ e) (L : R →+ R)
    (hL : ∀ r t : R, L (r ^ (p ^ e) * t) = r * L t) (h g : MvPowerSeries τ R) :
    semilinearLift_extract (p ^ e) c L (h ^ (p ^ e) * g) = h * semilinearLift_extract (p ^ e) c L g := by
  classical
  have hp0 : p ^ e ≠ 0 := pow_ne_zero _ (expChar_ne_zero R p)
  have hpow : h ^ (p ^ e) = map (iterateFrobenius R p e) (expand (p ^ e) hp0 h) :=
    (map_iterateFrobenius_expand p (expChar_ne_zero R p) h e).symm
  ext ν
  rw [semilinearLift_extract_coeff, coeff_mul, coeff_mul, map_sum]
  simp_rw [semilinearLift_extract_coeff]
  set i : (τ →₀ ℕ) × (τ →₀ ℕ) → (τ →₀ ℕ) × (τ →₀ ℕ) :=
    fun y => ((p ^ e) • y.1, (p ^ e) • y.2 + c) with hi
  have hinj : Set.InjOn i ↑(Finset.HasAntidiagonal.antidiagonal ν) := by
    intro y _ y' _ hyy
    simp only [hi, Prod.mk.injEq] at hyy
    exact Prod.ext (nsmul_right_injective hp0 hyy.1)
      (nsmul_right_injective hp0 (add_right_cancel hyy.2))
  have himg : (Finset.HasAntidiagonal.antidiagonal ν).image i ⊆ Finset.HasAntidiagonal.antidiagonal ((p ^ e) • ν + c) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    simp only [hi]
    rw [← add_assoc, ← smul_add, hy]
  rw [← Finset.sum_subset himg, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hi]
    rw [hpow, coeff_map, coeff_expand_smul, iterateFrobenius_def, hL]
  · intro x hx hxn
    rw [hpow, coeff_map]
    by_cases hd : ∀ t, p ^ e ∣ x.1 t
    · exfalso
      apply hxn
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      set γ : τ →₀ ℕ := Finsupp.mapRange (fun m => m / p ^ e) (Nat.zero_div _) x.1 with hγ
      have hγx : ∀ t, p ^ e * γ t = x.1 t := fun t => by
        rw [hγ, Finsupp.mapRange_apply]
        exact Nat.mul_div_cancel' (hd t)
      have heq : ∀ t, p ^ e * γ t + x.2 t = p ^ e * ν t + c t := fun t => by
        have := congrArg (fun f : τ →₀ ℕ => f t) hx
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul] at this
        rw [hγx t]
        exact this
      have hle : ∀ t, γ t ≤ ν t := fun t => by
        by_contra hlt
        push Not at hlt
        have h1 : p ^ e * (ν t + 1) ≤ p ^ e * γ t := Nat.mul_le_mul_left (p ^ e) hlt
        rw [mul_add, mul_one] at h1
        have := hc t
        have := heq t
        omega
      have h2 : ∀ t, x.2 t = p ^ e * (ν t - γ t) + c t := fun t => by
        have h3 : p ^ e * ν t = p ^ e * γ t + p ^ e * (ν t - γ t) := by
          rw [← mul_add, Nat.add_sub_cancel' (hle t)]
        have := heq t
        omega
      refine Finset.mem_image.2 ⟨(γ, ν - γ), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext t
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply]
        exact Nat.add_sub_cancel' (hle t)
      · refine Prod.ext ?_ ?_
        · ext t
          simp only [hi, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact hγx t
        · ext t
          simp only [hi, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, Finsupp.coe_tsub, Pi.sub_apply]
          exact (h2 t).symm
    · push Not at hd
      obtain ⟨t, ht⟩ := hd
      rw [coeff_expand_of_not_dvd (p ^ e) hp0 h ht, map_zero, zero_mul, map_zero]

theorem exists_semilinear_lift [Fact p.Prime] (e : ℕ) (ℓ : S.k →+ S.k)
    (hℓ : ∀ a c : S.k, ℓ (a ^ (p ^ e) * c) = a * ℓ c) (ψ : S.Ser ≃ₐ[S.k] S.Ser) :
    ∃ Ps : S.Lam →+ S.Lam, (∀ h g : S.Lam, Ps (h ^ (p ^ e) * g) = h * Ps g) ∧
      ∀ G : S.Lam, S.red (Ps (C (PowerSeries.X ^ (p ^ e - 1)) * G)) =
        ψ (fun ν => ℓ (coeff ((p ^ e) • ν + Finsupp.equivFunOnFinite.symm (fun _ => p ^ e - 1))
          (ψ.symm (S.red G)))) := by
  classical
  have hq1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

  set Llam : PowerSeries S.k →+ PowerSeries S.k :=
    semilinearLift_extract (τ := Unit) (p ^ e) (Finsupp.single () (p ^ e - 1)) ℓ with hLlam
  have hLlams : ∀ r t : PowerSeries S.k, Llam (r ^ (p ^ e) * t) = r * Llam t := fun r t =>
    semilinearLift_extract_pow_mul (R := S.k) e _ (fun i => by simp; omega) ℓ hℓ r t
  have : CharP (PowerSeries S.k) p :=
    charP_of_injective_algebraMap (algebraMap S.k (PowerSeries S.k)).injective p
  set P0 : S.Lam →+ S.Lam :=
    semilinearLift_extract (τ := Fin n) (p ^ e) (Finsupp.equivFunOnFinite.symm (fun _ => p ^ e - 1)) Llam
    with hP0def
  have hP0 : ∀ h g : S.Lam, P0 (h ^ (p ^ e) * g) = h * P0 g := fun h g =>
    semilinearLift_extract_pow_mul (R := PowerSeries S.k) e _ (fun i => by simp; omega) Llam hLlams h g

  have hccψ : ∀ (φ : S.Ser ≃ₐ[S.k] S.Ser) s, constantCoeff (φ (X s)) = 0 := fun φ s => by
    have := semilinearLift_constantCoeff φ.toAlgHom (X s)
    simpa using this
  have hsubk : ∀ φ : S.Ser ≃ₐ[S.k] S.Ser, HasSubst (fun s => φ (X s)) := fun φ =>
    hasSubst_of_constantCoeff_zero (hccψ φ)
  have hψsub : ∀ (φ : S.Ser ≃ₐ[S.k] S.Ser) f, φ f = subst (fun s => φ (X s)) f := by
    intro φ f
    have := semilinearLift_algHom_ext φ.toAlgHom (substAlgHom (R := S.k) (hsubk φ)) fun s => by
      simp [subst_X (hsubk φ)]
    have h2 := congrArg (fun F => F f) this
    simpa using h2
  set lift : S.Ser → S.Lam := fun f =>
    MvPowerSeries.map (PowerSeries.C : S.k →+* PowerSeries S.k) f with hlift
  have hsubO : ∀ φ : S.Ser ≃ₐ[S.k] S.Ser, HasSubst (fun s => lift (φ (X s))) := fun φ =>
    hasSubst_of_constantCoeff_zero fun s => by
      simp [hlift, hccψ φ s]
  set Ψ := substAlgHom (R := PowerSeries S.k) (hsubO ψ) with hΨ
  set Φ := substAlgHom (R := PowerSeries S.k) (hsubO ψ.symm) with hΦ
  have hredC : ∀ f : S.Ser, MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) (lift f) = f :=
    fun f => by
      ext ν
      simp [hlift]
  have hred : ∀ (φ : S.Ser ≃ₐ[S.k] S.Ser) g,
      S.red (substAlgHom (R := PowerSeries S.k) (hsubO φ) g) = φ (S.red g) := by
    intro φ g
    rw [coe_substAlgHom, Setting.red, map_subst (hsubO φ)]
    simp_rw [hredC]
    rw [hψsub φ (MvPowerSeries.map _ g)]
  have hΨΦ : ∀ g, Ψ (Φ g) = g := by
    intro g
    rw [hΨ, hΦ, coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply (hsubO ψ.symm) (hsubO ψ)]
    have : (fun s => subst (fun i => lift (ψ (X i))) (lift (ψ.symm (X s)))) =
        (X : Fin n → S.Lam) := by
      funext s
      rw [hlift, ← map_subst (hsubk ψ), ← hψsub ψ, AlgEquiv.apply_symm_apply, map_X]
    rw [this, subst_self]
    rfl
  refine ⟨Ψ.toRingHom.toAddMonoidHom.comp (P0.comp Φ.toRingHom.toAddMonoidHom), ?_, ?_⟩
  · intro h g
    show Ψ (P0 (Φ (h ^ (p ^ e) * g))) = h * Ψ (P0 (Φ g))
    rw [map_mul, map_pow, hP0, map_mul, hΨΦ]
  · intro G
    show S.red (Ψ (P0 (Φ (C (PowerSeries.X ^ (p ^ e - 1)) * G)))) = _
    rw [hΨ, hred ψ]
    congr 1
    have hΦC : Φ (C (PowerSeries.X ^ (p ^ e - 1)) * G) =
        C (PowerSeries.X ^ (p ^ e - 1)) * Φ G := by
      rw [map_mul]
      congr 1
      exact Φ.commutes _
    rw [hΦC]
    have hΦred : S.red (Φ G) = ψ.symm (S.red G) := hred ψ.symm G
    ext ν
    rw [← hΦred]
    show PowerSeries.constantCoeff (coeff ν (P0 (C (PowerSeries.X ^ (p ^ e - 1)) * Φ G))) =
      ℓ (coeff _ (MvPowerSeries.map PowerSeries.constantCoeff (Φ G)))
    rw [hP0def, semilinearLift_extract_coeff, coeff_C_mul, coeff_map]
    have key : ∀ t : PowerSeries S.k, PowerSeries.constantCoeff
        (Llam (PowerSeries.X ^ (p ^ e - 1) * t)) = ℓ (PowerSeries.constantCoeff t) := by
      intro t
      have h1 : PowerSeries.constantCoeff (Llam (PowerSeries.X ^ (p ^ e - 1) * t)) =
          ℓ (PowerSeries.coeff (p ^ e - 1) (PowerSeries.X ^ (p ^ e - 1) * t)) := by
        rw [hLlam]
        show ℓ (MvPowerSeries.coeff ((p ^ e) • (0 : Unit →₀ ℕ) + Finsupp.single () (p ^ e - 1)) _) = _
        rw [smul_zero, zero_add]
        rfl
      rw [h1, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact key _

end Setting

end LimitLemma

end LargeCharacteristic

end
