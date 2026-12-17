import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.LimitLemma.FirstVariableSplit
import LargeCharacteristic.LimitLemma.Hasse.ExpansionHasse

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries FormalInverseFunction

universe u

def linearChangeFamily {σ R : Type*} [Fintype σ] [CommSemiring R] (N : Matrix σ σ R) :
    σ → MvPowerSeries σ R :=
  fun i => ∑ l, C (N i l) * X l

theorem linearChange_linearPart {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]
    (N : Matrix σ σ k) (i t : σ) : linearPart (linearChangeFamily N i) t = N i t := by
  simp only [linearChangeFamily, linearPart, map_sum, coeff_C_mul, coeff_X,
    Finsupp.single_left_inj one_ne_zero]
  simp

theorem linearChange_isParameters {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]
    (N : Matrix σ σ k) (hN : IsUnit N.det) : IsParameters (linearChangeFamily N) := by
  refine ⟨fun i => Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal l),
    ?_⟩
  have h : (fun i => linearPart (linearChangeFamily N i)) = fun i => N i := by
    funext i t
    exact linearChange_linearPart N i t
  rw [h]
  exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det N).2 hN)

theorem linearChange_family_comp {σ R : Type*} [Fintype σ] [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (f : MvPowerSeries σ R →ₐ[R] A) (M N : Matrix σ σ R) (y : σ → A)
    (hf : ∀ l, f (X l) = ∑ m, algebraMap R A (N l m) * y m) (i : σ) :
    f (linearChangeFamily M i) = ∑ m, algebraMap R A ((M * N) i m) * y m := by
  have hC : ∀ c : R, f (C c) = algebraMap R A c := fun c => by
    have h1 := f.commutes c
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
  unfold linearChangeFamily
  rw [map_sum]
  calc ∑ l, f (C (M i l) * X l) =
        ∑ l, ∑ m, algebraMap R A (M i l) * (algebraMap R A (N l m) * y m) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, hC, hf, Finset.mul_sum]
    _ = ∑ m, algebraMap R A ((M * N) i m) * y m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul]
        ring

def linearChangeEquiv {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k] (N : Matrix σ σ k)
    (hN : IsUnit N.det) : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k :=
  ((isParameters_iff_isStraightenable _).1 (linearChange_isParameters N hN)).choose.symm

theorem linearChangeEquiv_X {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]
    (N : Matrix σ σ k) (hN : IsUnit N.det) (i : σ) :
    linearChangeEquiv N hN (X i) = linearChangeFamily N i := by
  have h := ((isParameters_iff_isStraightenable _).1 (linearChange_isParameters N hN)).choose_spec i
  unfold linearChangeEquiv
  rw [AlgEquiv.symm_apply_eq, h]

theorem linearChangeEquiv_symm_X {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]
    (N : Matrix σ σ k) (hN : IsUnit N.det) (i : σ) :
    (linearChangeEquiv N hN).symm (X i) = linearChangeFamily N⁻¹ i := by
  classical
  rw [AlgEquiv.symm_apply_eq]
  have h := linearChange_family_comp (A := MvPowerSeries σ k) (linearChangeEquiv N hN).toAlgHom
    N⁻¹ N X (fun l => by
      show linearChangeEquiv N hN (X l) = _
      rw [linearChangeEquiv_X, linearChangeFamily]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]) i
  rw [Matrix.nonsing_inv_mul N hN] at h
  change linearChangeEquiv N hN (linearChangeFamily N⁻¹ i) = _ at h
  rw [h]
  simp [Matrix.one_apply]

theorem linearChange_coeff_mem {σ K : Type*} [Fintype σ] [Field K] (T : Subring K)
    (ψ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K) (hψ : ∀ s e, coeff e (ψ (X s)) ∈ T)
    {F : MvPowerSeries σ K} (hF : ∀ e, coeff e F ∈ T) (e : σ →₀ ℕ) : coeff e (ψ F) ∈ T := by
  classical
  let R : Subring (MvPowerSeries σ K) := (MvPowerSeries.map T.subtype).range
  have hR : ∀ G : MvPowerSeries σ K, (∀ d, coeff d G ∈ T) → G ∈ R := by
    intro G hG
    refine ⟨fun d => ⟨coeff d G, hG d⟩, ?_⟩
    ext d
    rfl
  have hR' : ∀ G ∈ R, ∀ d, coeff d G ∈ T := by
    rintro _ ⟨G₀, rfl⟩ d
    rw [coeff_map]
    exact (coeff d G₀).2
  set N := e.degree + 1
  set P := truncTotal N F
  have hPT : ∀ d, MvPolynomial.coeff d P ∈ T := by
    intro d
    by_cases hd : d.degree < N
    · rw [coeff_truncTotal _ hd]
      exact hF d
    · rw [coeff_truncTotal_eq_zero _ (not_lt.1 hd)]
      exact T.zero_mem
  have hPR : ψ (P : MvPowerSeries σ K) ∈ R := by
    have hCR : ∀ c ∈ T, (C c : MvPowerSeries σ K) ∈ R := fun c hc => hR _ fun d => by
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact T.zero_mem
    have hψC : ∀ c : K, ψ (C c) = C c := fun c => by
      have h1 := ψ.commutes c
      rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [MvPolynomial.as_sum P, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
    refine Subring.sum_mem _ fun d _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, map_mul, map_finsuppProd,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, hψC]
    refine Subring.mul_mem _ (hCR _ (hPT d)) ?_
    simp only [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    exact Subring.prod_mem _ fun s _ => Subring.pow_mem _ (hR _ (hψ s)) _
  have hrest : ψ (F - (P : MvPowerSeries σ K)) ∈ seriesMaximalIdeal σ K ^ N := by
    refine algEquiv_mem_pow ψ ?_
    rw [← le_seriesOrder_iff_mem_pow]
    refine nat_le_order fun x hx => ?_
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hx, sub_self]
  have h0 : coeff e (ψ (F - (P : MvPowerSeries σ K))) = 0 := by
    rw [← le_seriesOrder_iff_mem_pow] at hrest
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hrest)
  have hsplit : ψ F = ψ (P : MvPowerSeries σ K) + ψ (F - (P : MvPowerSeries σ K)) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, map_add, h0, add_zero]
  exact hR' _ hPR e

theorem linearChange_inv_mul_sum {k K : Type*} [Field k] [CommRing K] (A : k →+* K) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) k) (hM : IsUnit M.det) (v : Fin m → K) (i : Fin m) :
    ∑ l, A (M⁻¹ i l) * ∑ r, A (M l r) * v r = v i := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  have h : ∀ r, ∑ l, A (M⁻¹ i l * M l r) * v r = A ((M⁻¹ * M) i r) * v r := fun r => by
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  simp_rw [h, Matrix.nonsing_inv_mul M hM, Matrix.one_apply]
  simp

theorem linearChange_inv_map {K L : Type*} [Field K] [Field L] (A : K →+* L) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) : (M.map A)⁻¹ = M⁻¹.map A := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hM, Matrix.map_one _ (map_zero A) (map_one A)]

theorem linearChange_ideal_perm {σ k : Type*} [Fintype σ] [Field k] (C₀ C₁ : Centre σ k)
    (e : σ ≃ σ) (hY : C₁.Y = C₀.Y ∘ e) (hw : C₁.w = C₀.w ∘ e) (a : ℝ) :
    C₁.ideal a = C₀.ideal a := by
  have key : ∀ b : σ →₀ ℕ, familyMonomial C₁.Y b = familyMonomial C₀.Y (b.equivMapDomain e) ∧
      exponentWeight C₁.w b = exponentWeight C₀.w (b.equivMapDomain e) := by
    intro b
    constructor
    · simp only [familyMonomial, hY, Function.comp_apply, Finsupp.equivMapDomain_apply]
      exact (Fintype.prod_equiv e _ _ (fun s => by simp)).symm.trans rfl |>.symm
    · simp only [exponentWeight, hw, Function.comp_apply, Finsupp.equivMapDomain_apply]
      exact (Fintype.sum_equiv e _ _ (fun s => by simp))
  unfold Centre.ideal
  congr 1
  ext g
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.equivMapDomain e, (key b).2 ▸ hb, ((key b).1).symm⟩
  · rintro ⟨b, hb, rfl⟩
    have hb' : (b.equivMapDomain e.symm).equivMapDomain e = b := by
      rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl]
    refine ⟨b.equivMapDomain e.symm, ?_, ?_⟩
    · rw [(key _).2, hb']
      exact hb
    · rw [(key _).1, hb']

theorem linearChange_ideal_map {σ k : Type*} [Fintype σ] [Field k] (C₀ : Centre σ k)
    (ψ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k) (C₁ : Centre σ k)
    (hY : C₁.Y = fun s => ψ (C₀.Y s)) (hw : C₁.w = C₀.w) (a : ℝ) :
    C₁.ideal a = Ideal.map ψ (C₀.ideal a) := by
  unfold Centre.ideal
  rw [Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨familyMonomial C₀.Y b, ⟨b, by rwa [hw] at hb, rfl⟩, ?_⟩
    simp [familyMonomial, hY, map_prod, map_pow]
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, by rwa [hw], by simp [familyMonomial, hY, map_prod, map_pow]⟩

namespace Setting

variable {p n : ℕ}

abbrev constK' (S : Setting.{u} p n) : S.k →+* S.K' :=
  (algebraMap (PowerSeries S.k) S.K').comp PowerSeries.C

theorem linearChange_det_map_inv (S : Setting.{u} p n) {M : Matrix (Fin n) (Fin n) S.k}
    (hM : IsUnit M.det) : IsUnit (M⁻¹.map S.constK').det := by
  have h : (M⁻¹.map S.constK').det = S.constK' M⁻¹.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact (Matrix.isUnit_nonsing_inv_det M hM).map _

def linearChangeB (S : Setting.{u} p n) {M : Matrix (Fin n) (Fin n) S.k} (hM : IsUnit M.det) :
    S.BB ≃ₐ[S.K'] S.BB :=
  linearChangeEquiv (M⁻¹.map S.constK') (S.linearChange_det_map_inv hM)

theorem linearChangeB_X (S : Setting.{u} p n) {M : Matrix (Fin n) (Fin n) S.k}
    (hM : IsUnit M.det) (l : Fin n) :
    S.linearChangeB hM (X l) = ∑ m, C (S.constK' (M⁻¹ l m)) * X m :=
  linearChangeEquiv_X _ _ l

theorem linearChangeB_symm_X (S : Setting.{u} p n) {M : Matrix (Fin n) (Fin n) S.k}
    (hM : IsUnit M.det) (l : Fin n) :
    (S.linearChangeB hM).symm (X l) = ∑ m, C (S.constK' (M l m)) * X m := by
  unfold linearChangeB
  rw [linearChangeEquiv_symm_X, linearChange_inv_map _ _ (Matrix.isUnit_nonsing_inv_det M hM),
    Matrix.nonsing_inv_nonsing_inv M hM]
  rfl

def linearChangeXi (S : Setting.{u} p n) (M : Matrix (Fin n) (Fin n) S.k) (i : Fin n) : S.K' :=
  ∑ l, S.constK' (M i l) * S.xi l

theorem linearChange_centre_isParameters (S : Setting.{u} p n)
    {M : Matrix (Fin n) (Fin n) S.k} (hM : IsUnit M.det) (e : Fin n ≃ Fin n) :
    IsParameters (fun i => S.linearChangeB hM (S.centre.Y (e i))) := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable S.centre.Y).1 S.centre.isParameters
  refine (isParameters_iff_isStraightenable _).2
    ⟨((S.linearChangeB hM).symm.trans φ).trans (renameEquiv S.K' e.symm), fun i => ?_⟩
  simp [hφ, rename_X]

def linearChange (S : Setting.{u} p n) {M : Matrix (Fin n) (Fin n) S.k} (hM : IsUnit M.det)
    (e : Fin n ≃ Fin n) : Setting.{u} p n where
  k := S.k
  K' := S.K'
  xi := S.linearChangeXi M
  xi_isIntegral i := IsIntegral.sum _ fun l _ => isIntegral_algebraMap.mul (S.xi_isIntegral l)
  xi_nonunit i y hy := by
    have : IsLocalRing (ExpansionSmall.Oint S) :=
      S.integralClosure_isDiscreteValuationRing.1.toIsLocalRing
    have hmem : (⟨S.linearChangeXi M i, (mem_integralClosure_iff _ _).2
        (IsIntegral.sum _ fun l _ => isIntegral_algebraMap.mul (S.xi_isIntegral l))⟩ :
          ExpansionSmall.Oint S) ∈ IsLocalRing.maximalIdeal (ExpansionSmall.Oint S) := by
      have he : (⟨S.linearChangeXi M i, (mem_integralClosure_iff _ _).2
          (IsIntegral.sum _ fun l _ => isIntegral_algebraMap.mul (S.xi_isIntegral l))⟩ :
            ExpansionSmall.Oint S) = ∑ l, (⟨S.constK' (M i l), (mem_integralClosure_iff _ _).2
              isIntegral_algebraMap⟩ : ExpansionSmall.Oint S) *
            ⟨S.xi l, (mem_integralClosure_iff _ _).2 (S.xi_isIntegral l)⟩ := by
        apply Subtype.ext
        simp [linearChangeXi]
      rw [he]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _
        (ExpansionHasse.mk_mem_maximalIdeal S (S.xi_isIntegral l) (S.xi_nonunit l))
    exact ExpansionHasse.mul_ne_one_of_mem_maximalIdeal S hmem y hy
  centre := ⟨fun i => S.linearChangeB hM (S.centre.Y (e i)), fun i => S.centre.w (e i),
    S.linearChange_centre_isParameters hM e, fun i => S.centre.nonneg _⟩

theorem linearChange_Fbar (S : Setting.{u} p n) {M : Matrix (Fin n) (Fin n) S.k}
    (hM : IsUnit M.det) (e : Fin n ≃ Fin n) (a : ℝ) :
    (S.linearChange hM e).Fbar a =
      Ideal.map (linearChangeEquiv M⁻¹ (Matrix.isUnit_nonsing_inv_det M hM) : S.Ser ≃ₐ[S.k] S.Ser)
        (S.Fbar a) := by
  classical
  set ψ := S.linearChangeB hM with hψdef
  set Xc : Fin n → S.Lam := fun i => ∑ l, C (PowerSeries.C (M⁻¹ i l)) * X l with hXc
  have hredXc : ∀ i, S.red (Xc i) = linearChangeFamily M⁻¹ i := fun i => by
    simp [Xc, Setting.red, linearChangeFamily, map_sum]
  have hX : S.IsCoordinates Xc := by
    unfold Setting.IsCoordinates
    simp only [hredXc]
    exact linearChange_isParameters _ (Matrix.isUnit_nonsing_inv_det M hM)
  obtain ⟨Φ, hΦ⟩ := S.exists_algEquiv_of_isCoordinates hX
  set φ := linearChangeEquiv M⁻¹ (Matrix.isUnit_nonsing_inv_det M hM) with hφdef
  have hφ : ∀ i, φ (X i) = S.red (Xc i) := fun i => by rw [linearChangeEquiv_X, hredXc]
  have hred : ∀ g, S.red (Φ g) = φ (S.red g) := UbarHasse.red_algEquiv S Φ hΦ φ hφ
  have hexp := (S.linearChange hM e).io_isExpansion
  let io' : S.Lam →+* S.BB := (S.linearChange hM e).io
  have F1 : ∀ c, io' (C c) = C (algebraMap (PowerSeries S.k) S.K' c) := fun c => hexp.apply_C c
  have F2 : ∀ i, io' (X i) = C (S.linearChangeXi M i) + X i := fun i => hexp.apply_X i
  have F3 : ∀ g d, IsIntegral (PowerSeries S.k) (coeff d (io' g)) := fun g d =>
    hexp.isIntegral_coeff g d
  let Θ : S.Lam →+* S.BB :=
    ψ.symm.toRingEquiv.toRingHom.comp (io'.comp Φ.toRingEquiv.toRingHom)
  have hΘ : S.IsExpansion Θ := by
    refine ⟨fun c => ?_, fun i => ?_, fun g d => ?_⟩
    · show ψ.symm (io' (Φ (C c))) = C (algebraMap _ _ c)
      rw [UbarHasse.lam_algEquiv_C S Φ c, F1 c]
      exact ExpansionHasse.algEquiv_C S ψ.symm _
    · show ψ.symm (io' (Φ (X i))) = C (S.xi i) + X i
      rw [hΦ i]
      have h1 : io' (Xc i) =
          ∑ l, C (S.constK' (M⁻¹ i l)) * (C (S.linearChangeXi M l) + X l) := by
        simp only [Xc, map_sum, map_mul, F1, F2]
        rfl
      rw [h1, map_sum]
      simp only [map_mul, map_add, ExpansionHasse.algEquiv_C, hψdef, linearChangeB_symm_X,
        mul_add, Finset.sum_add_distrib]
      congr 1
      · have h2 := linearChange_inv_mul_sum ((C : S.K' →+* S.BB).comp S.constK') M hM
          (fun r => C (S.xi r)) i
        simp only [RingHom.comp_apply] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [linearChangeXi, map_sum, map_mul]
      · have h2 := linearChange_inv_mul_sum ((C : S.K' →+* S.BB).comp S.constK') M hM X i
        simp only [RingHom.comp_apply] at h2
        exact h2
    · show IsIntegral _ (coeff d (ψ.symm (io' (Φ g))))
      have h1 := linearChange_coeff_mem (integralClosure (PowerSeries S.k) S.K').toSubring ψ.symm
        (fun s d' => by
          rw [hψdef, linearChangeB_symm_X, map_sum]
          refine Subring.sum_mem _ fun m _ => ?_
          rw [coeff_C_mul]
          refine Subring.mul_mem _ ((mem_integralClosure_iff _ _).2 isIntegral_algebraMap) ?_
          rw [coeff_X]
          split_ifs
          · exact Subring.one_mem _
          · exact Subring.zero_mem _)
        (fun d' => (mem_integralClosure_iff _ _).2 (F3 (Φ g) d')) d
      exact (mem_integralClosure_iff _ _).1 h1
  have hΘeq : Θ = S.io := S.isExpansion_eq hΘ S.io_isExpansion
  have hio : ∀ g, io' (Φ g) = ψ (S.io g) := fun g => by
    have h1 : ψ.symm (io' (Φ g)) = S.io g := congrArg (fun f => f g) hΘeq
    rw [← h1, AlgEquiv.apply_symm_apply]
  let Ce : Centre (Fin n) S.K' := ⟨fun i => ψ (S.centre.Y (e i)), fun i => S.centre.w (e i),
    S.linearChange_centre_isParameters hM e, fun i => S.centre.nonneg _⟩
  have hcentre : Ce.ideal a = Ideal.map ψ (S.centre.ideal a) := by
    let C1 : Centre (Fin n) S.K' := ⟨fun s => ψ (S.centre.Y s), S.centre.w,
      S.linearChange_centre_isParameters hM (Equiv.refl _), S.centre.nonneg⟩
    rw [linearChange_ideal_perm C1 Ce e rfl rfl a, linearChange_ideal_map S.centre ψ C1 rfl rfl a]
  have hmemL : ∀ g, io' (Φ g) ∈ Ce.ideal a ↔ S.io g ∈ S.centre.ideal a := by
    intro g
    rw [hio, hcentre]
    constructor
    · intro h
      obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ ψ.surjective).1 h
      rwa [ψ.injective hxe] at hx
    · exact Ideal.mem_map_of_mem _
  show Ideal.map S.red (Ideal.comap io' (Ce.ideal a)) =
    Ideal.map φ (Ideal.map S.red (Ideal.comap S.io (S.centre.ideal a)))
  ext y
  rw [Ideal.mem_map_iff_of_surjective _ (UbarHasse.red_surjective S),
    Ideal.mem_map_iff_of_surjective _ φ.surjective]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨S.red (Φ.symm g), Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ?_), ?_⟩
    · rw [← hmemL, AlgEquiv.apply_symm_apply]
      exact hg
    · rw [← hred, AlgEquiv.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (UbarHasse.red_surjective S)).1 hz
    refine ⟨Φ g, Ideal.mem_comap.2 ((hmemL g).2 (Ideal.mem_comap.1 hg)), ?_⟩
    rw [hred]

end Setting

end LimitLemma

end LargeCharacteristic

end
