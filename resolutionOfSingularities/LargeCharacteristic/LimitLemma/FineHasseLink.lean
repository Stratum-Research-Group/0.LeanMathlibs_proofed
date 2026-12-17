import LargeCharacteristic.LimitLemma.FineHasseCompat

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries FineHasseCompat
open scoped ENNReal NNReal

universe u

theorem fineHasseLink_coefMap_C {σ R R' : Type*} [CommRing R] [CommRing R']
    (θ : R →+* PowerSeries R') (a : R) :
    FineHasseSeries.coefMap σ θ (C a) = PowerSeries.map (C : R' →+* MvPowerSeries σ R') (θ a) := by
  classical
  ext s e
  rw [FineHasseSeries.coeff_coeff_coefMap, PowerSeries.coeff_map, coeff_C, coeff_C]
  split_ifs <;> simp

theorem fineHasseLink_coefMap_X {σ R R' : Type*} [CommRing R] [CommRing R']
    (θ : R →+* PowerSeries R') (l : σ) :
    FineHasseSeries.coefMap σ θ (X l) = PowerSeries.C (X l) := by
  classical
  ext m e
  rw [FineHasseSeries.coeff_coeff_coefMap, coeff_X, PowerSeries.coeff_C]
  split_ifs with h1 h2 h2
  · subst h2; simp [coeff_X, h1]
  · simp [map_one, PowerSeries.coeff_one, h2]
  · subst h2; simp [coeff_X, h1]
  · simp

theorem fineHasseLink_hasseDerivRing_C {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (i : σ) (s : ℕ) (a : R) :
    hasseDerivRing (Finsupp.single i s) (C a : MvPowerSeries σ R) = if s = 0 then C a else 0 := by
  ext e
  have h : coeff e (hasseDerivRing (Finsupp.single i s) (C a : MvPowerSeries σ R)) =
      (∏ t, (((e t + (Finsupp.single i s) t).choose ((Finsupp.single i s) t) : ℕ) : R)) *
        coeff (e + Finsupp.single i s) (C a) := rfl
  rw [h]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [if_neg hs.ne', map_zero, coeff_C, if_neg, mul_zero]
    intro h0
    have := congrArg (fun f : σ →₀ ℕ => f i) h0
    simp at this
    omega

theorem fineHasseLink_hasseDerivRing_zero {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (i : σ) (g : MvPowerSeries σ R) : hasseDerivRing (Finsupp.single i 0) g = g := by
  ext e
  have h : coeff e (hasseDerivRing (Finsupp.single i 0) g) =
      (∏ t, (((e t + (Finsupp.single i 0) t).choose ((Finsupp.single i 0) t) : ℕ) : R)) *
        coeff (e + Finsupp.single i 0) g := rfl
  rw [h]
  simp

theorem fineHasseLink_hasseDerivRing_one_X {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (i l : σ) :
    hasseDerivRing (Finsupp.single i 1) (X l : MvPowerSeries σ R) = if l = i then 1 else 0 := by
  ext e
  have h : coeff e (hasseDerivRing (Finsupp.single i 1) (X l : MvPowerSeries σ R)) =
      (∏ t, (((e t + (Finsupp.single i 1) t).choose ((Finsupp.single i 1) t) : ℕ) : R)) *
        coeff (e + Finsupp.single i 1) (X l) := rfl
  rw [h, coeff_X]
  by_cases hl : l = i
  · subst hl
    rw [if_pos rfl, coeff_one]
    by_cases he : e = 0
    · subst he
      simp [Finsupp.single_apply]
    · rw [if_neg he, if_neg, mul_zero]
      intro h2
      apply he
      ext t
      have := congrArg (fun f : σ →₀ ℕ => f t) h2
      by_cases ht : t = l
      · subst ht; simpa using this
      · simpa [Finsupp.single_apply, Ne.symm ht] using this
  · rw [if_neg hl, map_zero, if_neg, mul_zero]
    intro h2
    have := congrArg (fun f : σ →₀ ℕ => f i) h2
    simp [Ne.symm hl] at this

theorem fineHasseLink_hasseDerivRing_X_of_two_le {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (i l : σ) {s : ℕ} (hs : 2 ≤ s) :
    hasseDerivRing (Finsupp.single i s) (X l : MvPowerSeries σ R) = 0 := by
  ext e
  have h : coeff e (hasseDerivRing (Finsupp.single i s) (X l : MvPowerSeries σ R)) =
      (∏ t, (((e t + (Finsupp.single i s) t).choose ((Finsupp.single i s) t) : ℕ) : R)) *
        coeff (e + Finsupp.single i s) (X l) := rfl
  rw [h, coeff_X, if_neg, mul_zero, map_zero]
  intro h2
  have := congrArg (fun f : σ →₀ ℕ => f i) h2
  by_cases hl : l = i
  · subst hl
    simp at this
    omega
  · simp [Ne.symm hl] at this
    omega

section Generic

variable {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F]

theorem fineHasseLink_avec_tau (φY : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F)
    (T : MvPowerSeries σ F →+* PowerSeries (MvPowerSeries σ F)) (Y : σ → MvPowerSeries σ F)
    (hφY : ∀ s, φY (Y s) = X s) (hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g) (j : σ)
    (e : Option σ →₀ ℕ) (he : e none = 0) :
    coeff e (avec φY T Y (some j)) = coeff e (X (some j)) := by
  have h1 : (X (some j) : MvPowerSeries (Option σ) F) =
      (optionEquivLeft σ F).symm (PowerSeries.C (X j)) := (inclHom_X j).symm
  simp only [avec, Option.elim]
  rw [h1, coeff_symm, coeff_symm, he, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
  show coeff (Finsupp.some e) (φY (Y j)) = _
  rw [hφY]

theorem fineHasseLink_weight_avec (w : σ → ℝ) (t : ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (A : Option σ → MvPowerSeries (Option σ) F) (j : σ)
    (h : ENNReal.ofReal (w j + Δ) ≤ WeightedInitialForm.weightInf
      (FineHasseEstimate.weightPlus w t) (A (some j) - X (some j))) :
    ENNReal.ofReal (w j) ≤ WeightedInitialForm.weightInf (FineHasseEstimate.weightPlus w t)
      (A (some j)) := by
  have e : A (some j) = X (some j) + (A (some j) - X (some j)) := by ring
  rw [e]
  refine le_trans (le_min ?_ ?_) (FineHasseWeight.min_le_weightInf_add _ _ _)
  · rw [FineHasseWeight.weightInf_X]
    rfl
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h

theorem fineHasseLink_isParameters_comp {Z : σ → MvPowerSeries σ F} (hZ : IsParameters Z)
    (φY : MvPowerSeries σ F ≃ₐ[F] MvPowerSeries σ F) : IsParameters fun l => φY (Z l) := by
  obtain ⟨φZ, hφZ⟩ := (isParameters_iff_isStraightenable Z).1 hZ
  refine (isParameters_iff_isStraightenable _).2 ⟨φY.symm.trans φZ, fun l => ?_⟩
  simp [hφZ]

end Generic

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem fineHasseLink_phi_C (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (a : PowerSeries S.k) :
    φ (C a) = C a := by
  have := φ.commutes a
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

theorem fineHasseLink_io_C (a : PowerSeries S.k) :
    S.io (C a) = C (algebraMap (PowerSeries S.k) S.K' a) :=
  S.io_isExpansion.apply_C a

theorem fineHasseLink_ev_integral (g : S.Lam) : IsIntegral (PowerSeries S.k) (S.ev g) := by
  have := S.io_isExpansion.isIntegral_coeff g 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem fineHasseLink_cc_coord {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc) (l : Fin n) :
    PowerSeries.constantCoeff (constantCoeff (Xc l)) = 0 := by
  have h := mem_seriesMaximalIdeal.1 (hX.mem_maximalIdeal l)
  rw [red, constantCoeff_map] at h
  exact h

theorem fineHasseLink_io_eq {Xc : Fin n → S.Lam} (l : Fin n) :
    S.io (Xc l) = S.recentred Xc l + C (S.ev (Xc l)) := by
  rw [recentred]
  ring

theorem fineHasseLink_compat {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l)
    (T : S.BB →+* PowerSeries S.BB) (hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g)
    (G : S.Lam →+* PowerSeries S.Lam)
    (hC : ∀ a, T (S.io (C a)) = PowerSeries.map (S.io.comp φ.toRingEquiv.toRingHom) (G (C a)))
    (hXl : ∀ l, T (S.io (Xc l)) = PowerSeries.map (S.io.comp φ.toRingEquiv.toRingHom) (G (X l)))
    (g : S.Lam) :
    T (S.io g) = PowerSeries.map (S.io.comp φ.toRingEquiv.toRingHom) (G (φ.symm g)) := by
  classical
  let F : S.Lam →+* PowerSeries S.BB := T.comp (S.io.comp φ.toRingEquiv.toRingHom)
  let G' : S.Lam →+* PowerSeries S.BB :=
    (PowerSeries.map (S.io.comp φ.toRingEquiv.toRingHom)).comp G
  have hF : ∀ h, F h = T (S.io (φ h)) := fun h => rfl
  have hdist := fun l => S.fineHasseTransport_exists_dist (S.fineHasseLink_ev_integral (Xc l))
    (S.fineHasseTransport_ev_mul_ne_one (S.fineHasseLink_cc_coord hX l))
  choose P hPm hPd hPa using hdist
  let κ : PowerSeries S.BB →+* S.K' := (constantCoeff : S.BB →+* S.K').comp PowerSeries.constantCoeff
  have hκC : κ.comp (F.comp C) = algebraMap (PowerSeries S.k) S.K' := by
    ext1 a
    simp only [RingHom.comp_apply, κ]
    rw [hF, fineHasseLink_phi_C, hT0, fineHasseLink_io_C, constantCoeff_C]
  have hκX : ∀ l, κ (F (X l)) = S.ev (Xc l) := fun l => by
    simp only [κ, RingHom.comp_apply]
    rw [hF, hφ, hT0]
    rfl
  have e := FineHasseDivision.ringHom_ext P (kappaIdeal (Fin n) S.K')
    (fun x hx => eq_zero_of_forall_mem_kappaIdeal_pow hx) F G'
    (fun a => by rw [hF, fineHasseLink_phi_C]; exact hC a)
    (fun l => by rw [hF, hφ]; exact hXl l) hPm hPd
    (fun l => by
      show κ (F (Polynomial.eval₂ C (X l) (P l))) = 0
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hκX, hκC, ← Polynomial.aeval_def]
      exact hPa l)
  have := congrArg (fun ψ : S.Lam →+* PowerSeries S.BB => ψ (φ.symm g)) e
  simpa [F, G'] using this

theorem fineHasseLink_hasse {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) (i : Fin n) :
    ∃ Tr : S.BB →+* PowerSeries S.BB, (∀ g, PowerSeries.constantCoeff (Tr g) = g) ∧
      (∀ g : S.Lam, Tr (S.io g) = PowerSeries.map S.io
        (PowerSeries.mk fun s => φ (hasseDerivRing (Finsupp.single i s) (φ.symm g)))) ∧
      ∀ be : Fin n → ℝ, (∀ l, 0 ≤ be l) →
        (∀ l, ENNReal.ofReal (be l) ≤ S.centre.value (S.recentred Xc l)) →
        0 ≤ ∑ l, S.centre.w l - ∑ l, be l →
        ∀ (g : S.BB) (s : ℕ), S.centre.value g ≤ S.centre.value (PowerSeries.coeff s (Tr g)) +
          ENNReal.ofReal (s * (be i + 2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  classical
  set Z := S.recentred Xc with hZdef
  have hZp : IsParameters Z := S.isParameters_recentred hX
  obtain ⟨φZ, hφZ⟩ := (isParameters_iff_isStraightenable Z).1 hZp
  have hZ0 : ∀ l, constantCoeff (Z l) = 0 := fun l => mem_seriesMaximalIdeal.1 (hZp.mem_maximalIdeal l)
  let δ : Fin n → MvPowerSeries (Option (Fin n)) S.K' := fun l => if l = i then X none else 0
  have hδ : ∀ l, constantCoeff (δ l) = 0 := fun l => by
    simp only [δ]; split_ifs <;> simp
  have hb := hasSubst_bvec Z hZ0 δ hδ
  let θ : S.K' →+* PowerSeries S.K' := PowerSeries.C
  have hθ : ∀ c, PowerSeries.constantCoeff (θ c) = c := fun c => PowerSeries.constantCoeff_C c
  set T := transl φZ θ Z δ hb with hTdef
  have hEδ : ∀ l, optionEquivLeft (Fin n) S.K' (δ l) = if l = i then PowerSeries.X else 0 :=
    fun l => by
      simp only [δ]; split_ifs
      · exact optionEquivLeft_X_none
      · exact map_zero _
  have hδ0 : ∀ l, PowerSeries.constantCoeff (optionEquivLeft (Fin n) S.K' (δ l)) = 0 := fun l => by
    rw [hEδ]; split_ifs <;> simp
  have hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g := transl_constantCoeff φZ θ Z δ hb hθ hφZ hδ0
  have hTC : ∀ c, T (C c) = PowerSeries.C (C c) := fun c => by
    rw [hTdef, transl_C, PowerSeries.map_C]
  obtain ⟨G₀, hG₀⟩ := fineHasseTaylor_exists_hasseRingHom (σ := Fin n) (R := PowerSeries S.k) i
  have hG₀C : ∀ a, G₀ (C a) = PowerSeries.C (C a) := fun a => by
    ext1 s
    rw [hG₀, fineHasseLink_hasseDerivRing_C, PowerSeries.coeff_C]
  have hG₀X : ∀ l, G₀ (X l) = PowerSeries.C (X l) + if l = i then PowerSeries.X else 0 := fun l => by
    ext1 s
    rw [hG₀, map_add, PowerSeries.coeff_C]
    rcases Nat.lt_trichotomy s 1 with hs | rfl | hs
    · obtain rfl : s = 0 := by omega
      rw [fineHasseLink_hasseDerivRing_zero, if_pos rfl]
      split_ifs <;> simp
    · rw [fineHasseLink_hasseDerivRing_one_X, if_neg one_ne_zero, zero_add]
      split_ifs <;> simp
    · rw [fineHasseLink_hasseDerivRing_X_of_two_le i l hs, if_neg (by omega), zero_add]
      split_ifs
      · rw [PowerSeries.coeff_X, if_neg (by omega)]
      · simp
  have hcompat := S.fineHasseLink_compat hX φ hφ T hT0 G₀
    (fun a => by
      rw [fineHasseLink_io_C, hTC, hG₀C, PowerSeries.map_C]
      simp [fineHasseLink_phi_C, fineHasseLink_io_C])
    (fun l => by
      rw [fineHasseLink_io_eq, map_add, hTC, transl_Z φZ θ Z δ hb hφZ, hEδ, hG₀X, map_add,
        PowerSeries.map_C]
      have hφ' : φ.toRingEquiv.toRingHom (X l) = Xc l := hφ l
      split_ifs
      · rw [PowerSeries.map_X]
        simp only [RingHom.comp_apply]
        rw [hφ', fineHasseLink_io_eq, map_add]
        ring
      · rw [map_zero]
        simp only [RingHom.comp_apply]
        rw [hφ', fineHasseLink_io_eq, map_add]
        ring)
  refine ⟨T, hT0, fun g => ?_, ?_⟩
  · rw [hcompat g]
    ext1 s
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk, hG₀]
    rfl
  · intro be hbe0 hbeZ hΔ g s
    obtain ⟨φY, hφY⟩ := (isParameters_iff_isStraightenable S.centre.Y).1 S.centre.isParameters
    have ha := hasSubst_avec φY T S.centre.Y hφY hT0
    have hGL := fun j => FineHasseEstimate.weightInf_sub_X_ge S.centre.w S.centre.nonneg
      (be i + 2 * (∑ l, S.centre.w l - ∑ l, be l)) be hbe0 hΔ (by linarith [hbe0 i]) θ hθ
      (fun l => φY (Z l)) (fineHasseLink_isParameters_comp hZp φY)
      (fun l => by rw [← FineHasseWeight.value_eq_weightInf S.centre hφY]; exact hbeZ l)
      (avec φY T S.centre.Y) rfl
      (fun j e he => fineHasseLink_avec_tau φY T S.centre.Y hφY hT0 j e he)
      (fun l => if l = i then X none else 0)
      (fun l => by
        split_ifs with hl
        · subst hl
          rw [FineHasseWeight.weightInf_X]
          rfl
        · rw [FineHasseWeight.weightInf_zero]
          exact le_top)
      (fun l => by
        rw [← transl_conj φZ θ Z δ hb hθ φY S.centre.Y hφY ha, AlgEquiv.symm_apply_apply,
          transl_Z φZ θ Z δ hb hφZ, hEδ, map_add, PowerSeries.map_C]
        split_ifs
        · rw [PowerSeries.map_X, map_add, symm_X]
          rfl
        · rw [map_zero, add_zero, add_zero]
          rfl)
      j
    refine FineHasseWeight.value_le_value_coeff S.centre (by linarith [hbe0 i]) hφY T
      (fun j => fineHasseLink_weight_avec S.centre.w _ _ hΔ (avec φY T S.centre.Y) j (hGL j)) g s

theorem fineHasseLink_weight_tau {t : ℝ} (ht : 0 ≤ t) (w : Fin n → ℝ) (h : PowerSeries S.K')
    (h0 : PowerSeries.constantCoeff h = 0) :
    ENNReal.ofReal t ≤ WeightedInitialForm.weightInf (FineHasseEstimate.weightPlus w t)
      ((optionEquivLeft (Fin n) S.K').symm (PowerSeries.map (C : S.K' →+* S.BB) h)) := by
  classical
  refine le_iInf₂ fun e he => ?_
  rw [coeff_symm, PowerSeries.coeff_map, coeff_C] at he
  by_cases hs : Finsupp.some e = 0
  swap
  · rw [if_neg hs] at he
    exact absurd rfl he
  rw [if_pos hs] at he
  have hn : e none ≠ 0 := by
    intro hz
    rw [hz, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0] at he
    exact he rfl
  refine ENNReal.ofReal_le_ofReal ?_
  have hsome : ∀ j, e (some j) = 0 := fun j => by
    have := congrArg (fun f : Fin n →₀ ℕ => f j) hs
    simpa using this
  simp only [exponentWeight, Fintype.sum_option, FineHasseEstimate.weightPlus, Option.elim, hsome,
    Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have : (1 : ℝ) ≤ e none := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  nlinarith

theorem fineHasseLink_maxWeight_nonneg : 0 ≤ S.maxWeight :=
  Real.iSup_nonneg fun i => S.centre.nonneg i

theorem fineHasseLink_le_maxWeight (j : Fin n) : S.centre.w j ≤ S.maxWeight :=
  le_ciSup (Set.finite_range _).bddAbove j

theorem fineHasseLink_pbasis [Fact p.Prime] {ι : Type*} {B : ι → S.k} (hB : IsPBasis p B)
    (i₀ : ι) {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ l, φ (X l) = Xc l) :
    ∃ Tr : S.BB →+* PowerSeries S.BB,
      (∀ g, PowerSeries.constantCoeff (Tr g) = g) ∧
      (∀ c : S.K', ∃ f : PowerSeries S.K', Tr (C c) = PowerSeries.map C f) ∧
      (∀ g : S.Lam, Tr (S.io g) = PowerSeries.map S.io (PowerSeries.mk fun s => φ
        (PowerSeries.coeff s (FineHasseSeries.coefMap (Fin n) (S.fineHasseTaylor_O B i₀)
          (φ.symm g))))) ∧
      (∀ (g : S.BB) (s : ℕ), S.centre.value g ≤
        S.centre.value (PowerSeries.coeff s (Tr g)) + ENNReal.ofReal (s * S.maxWeight)) ∧
      ∀ be : Fin n → ℝ, (∀ l, 0 ≤ be l) →
        (∀ l, ENNReal.ofReal (be l) ≤ S.centre.value (S.recentred Xc l)) →
        (∀ l, 0 < be l → S.ev (Xc l) = 0) →
        0 ≤ ∑ l, S.centre.w l - ∑ l, be l →
        ∀ (g : S.BB) (s : ℕ), S.centre.value g ≤ S.centre.value (PowerSeries.coeff s (Tr g)) +
          ENNReal.ofReal (s * (2 * (∑ l, S.centre.w l - ∑ l, be l))) := by
  classical
  set Z := S.recentred Xc with hZdef
  have hZp : IsParameters Z := S.isParameters_recentred hX
  obtain ⟨φZ, hφZ⟩ := (isParameters_iff_isStraightenable Z).1 hZp
  have hZ0 : ∀ l, constantCoeff (Z l) = 0 := fun l => mem_seriesMaximalIdeal.1 (hZp.mem_maximalIdeal l)
  obtain ⟨θ, hθ, hθO⟩ := S.fineHasseTaylor_exists_K' hB i₀
  let h : Fin n → PowerSeries S.K' := fun l => PowerSeries.C (S.ev (Xc l)) - θ (S.ev (Xc l))
  have hh0 : ∀ l, PowerSeries.constantCoeff (h l) = 0 := fun l => by
    simp [h, hθ]
  let δ : Fin n → MvPowerSeries (Option (Fin n)) S.K' := fun l =>
    (optionEquivLeft (Fin n) S.K').symm (PowerSeries.map (C : S.K' →+* S.BB) (h l))
  have hEδ : ∀ l, optionEquivLeft (Fin n) S.K' (δ l) = PowerSeries.map (C : S.K' →+* S.BB) (h l) :=
    fun l => AlgEquiv.apply_symm_apply _ _
  have hδ : ∀ l, constantCoeff (δ l) = 0 := fun l => by
    simp only [δ]
    rw [constantCoeff_symm, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0, map_zero, constantCoeff_zero]
  have hδ0 : ∀ l, PowerSeries.constantCoeff (optionEquivLeft (Fin n) S.K' (δ l)) = 0 := fun l => by
    rw [hEδ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0, map_zero]
  have hb := hasSubst_bvec Z hZ0 δ hδ
  set T := transl φZ θ Z δ hb with hTdef
  have hT0 : ∀ g, PowerSeries.constantCoeff (T g) = g := transl_constantCoeff φZ θ Z δ hb hθ hφZ hδ0
  let G := FineHasseSeries.coefMap (Fin n) (S.fineHasseTaylor_O B i₀)
  have hcompat := S.fineHasseLink_compat hX φ hφ T hT0 G
    (fun a => by
      rw [fineHasseLink_io_C, hTdef, transl_C, hθO]
      show _ = PowerSeries.map (S.io.comp φ.toRingEquiv.toRingHom)
        (FineHasseSeries.coefMap (Fin n) (S.fineHasseTaylor_O B i₀) (C a))
      rw [fineHasseLink_coefMap_C]
      ext1 s
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_map]
      show _ = S.io (φ (C _))
      rw [fineHasseLink_phi_C, fineHasseLink_io_C])
    (fun l => by
      rw [fineHasseLink_io_eq, map_add, hTdef, transl_Z φZ θ Z δ hb hφZ, transl_C, hEδ]
      show _ = PowerSeries.map (S.io.comp φ.toRingEquiv.toRingHom)
        (FineHasseSeries.coefMap (Fin n) (S.fineHasseTaylor_O B i₀) (X l))
      rw [fineHasseLink_coefMap_X, PowerSeries.map_C]
      have hφ' : φ.toRingEquiv.toRingHom (X l) = Xc l := hφ l
      simp only [RingHom.comp_apply]
      rw [hφ', fineHasseLink_io_eq, map_add]
      simp only [h, map_sub, PowerSeries.map_C]
      ring)
  refine ⟨T, hT0, fun c => ⟨θ c, transl_C φZ θ Z δ hb c⟩, fun g => ?_, ?_, ?_⟩
  · rw [hcompat g]
    ext1 s
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  · intro g s
    obtain ⟨φY, hφY⟩ := (isParameters_iff_isStraightenable S.centre.Y).1 S.centre.isParameters
    exact FineHasseWeight.value_le_value_coeff S.centre S.fineHasseLink_maxWeight_nonneg hφY T
      (FineHasseWeight.weightInf_ge_of_constantCoeff S.centre S.fineHasseLink_maxWeight_nonneg
        S.fineHasseLink_le_maxWeight hφY T hT0) g s
  · intro be hbe0 hbeZ hev hΔ g s
    obtain ⟨φY, hφY⟩ := (isParameters_iff_isStraightenable S.centre.Y).1 S.centre.isParameters
    have ha := hasSubst_avec φY T S.centre.Y hφY hT0
    have hmapC : ∀ l, PowerSeries.map φY.toRingHom (PowerSeries.map (C : S.K' →+* S.BB) (h l)) =
        PowerSeries.map (C : S.K' →+* S.BB) (h l) := fun l => by
      ext1 s
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
      exact algEquiv_C φY _
    have hGL := fun j => FineHasseEstimate.weightInf_sub_X_ge S.centre.w S.centre.nonneg
      (2 * (∑ l, S.centre.w l - ∑ l, be l)) be hbe0 hΔ le_rfl θ hθ
      (fun l => φY (Z l)) (fineHasseLink_isParameters_comp hZp φY)
      (fun l => by rw [← FineHasseWeight.value_eq_weightInf S.centre hφY]; exact hbeZ l)
      (avec φY T S.centre.Y) rfl
      (fun j e he => fineHasseLink_avec_tau φY T S.centre.Y hφY hT0 j e he)
      δ
      (fun l => by
        rcases (hbe0 l).lt_or_eq with hpos | hzero
        · have hz : h l = 0 := by simp [h, hev l hpos]
          have : δ l = 0 := by simp [δ, hz]
          rw [this, FineHasseWeight.weightInf_zero]
          exact le_top
        · rw [← hzero, zero_add]
          exact S.fineHasseLink_weight_tau (by linarith) S.centre.w (h l) (hh0 l))
      (fun l => by
        rw [← transl_conj φZ θ Z δ hb hθ φY S.centre.Y hφY ha, AlgEquiv.symm_apply_apply,
          transl_Z φZ θ Z δ hb hφZ, hEδ, map_add, PowerSeries.map_C, hmapC, map_add]
        rfl)
      j
    refine FineHasseWeight.value_le_value_coeff S.centre (by linarith) hφY T
      (fun j => fineHasseLink_weight_avec S.centre.w _ _ hΔ (avec φY T S.centre.Y) j (hGL j)) g s

end Setting

end LimitLemma

end LargeCharacteristic

end
