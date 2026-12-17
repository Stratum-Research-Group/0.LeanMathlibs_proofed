import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Resolution.PolynomialRestriction

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

set_option backward.isDefEq.respectTransparency false

def IsDerivationAlong {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (F : A → B) : Prop :=
  (∀ x y, F (x + y) = F x + F y) ∧ ∀ x y, F (x * y) = φ x * F y + φ y * F x

section phider

variable {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B} {F : A → B}

theorem IsDerivationAlong.map_zero (hF : IsDerivationAlong φ F) : F 0 = 0 := by
  have := hF.1 0 0; simp at this; exact this

theorem IsDerivationAlong.map_one (hF : IsDerivationAlong φ F) : F 1 = 0 := by
  have := hF.2 1 1; simp only [mul_one, _root_.map_one, one_mul] at this; linear_combination -this

theorem IsDerivationAlong.map_pow (hF : IsDerivationAlong φ F) (x : A) (n : ℕ) :
    F (x ^ (n + 1)) = (n + 1 : B) * φ x ^ n * F x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hF.2, ih, _root_.map_pow]; push_cast; ring

theorem IsDerivationAlong.map_sum (hF : IsDerivationAlong φ F) {ι : Type*} (s : Finset ι) (f : ι → A) :
    F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hF.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.1, ih]

theorem isDerivationAlong_derivation (D : IntDerivation A) : IsDerivationAlong (RingHom.id A) D :=
  ⟨fun x y => _root_.map_add D x y, fun x y => by
    rw [Derivation.leibniz]; simp only [smul_eq_mul, RingHom.id_apply]⟩

theorem isDerivationAlong_derivation_comp (D : IntDerivation B) (φ : A →+* B) : IsDerivationAlong φ (fun x => D (φ x)) :=
  ⟨fun x y => by simp, fun x y => by
    dsimp only; rw [_root_.map_mul, Derivation.leibniz]; simp only [smul_eq_mul]⟩

theorem isDerivationAlong_comp_derivation (D : IntDerivation A) (φ : A →+* B) : IsDerivationAlong φ (fun x => φ (D x)) :=
  ⟨fun x y => by simp, fun x y => by
    dsimp only; rw [Derivation.leibniz]; simp only [smul_eq_mul, _root_.map_add, _root_.map_mul]⟩

theorem isDerivationAlong_commutator (D1 D2 : IntDerivation A) : IsDerivationAlong (RingHom.id A) (fun x => D1 (D2 x) - D2 (D1 x)) :=
  ⟨fun x y => by simp; ring, fun x y => by simp [Derivation.leibniz, smul_eq_mul]; ring⟩

theorem IsDerivationAlong.sub {G : A → B} (hF : IsDerivationAlong φ F) (hG : IsDerivationAlong φ G) :
    IsDerivationAlong φ (fun x => F x - G x) :=
  ⟨fun x y => by dsimp only; rw [hF.1, hG.1]; ring, fun x y => by dsimp only; rw [hF.2, hG.2]; ring⟩

theorem IsDerivationAlong.add {G : A → B} (hF : IsDerivationAlong φ F) (hG : IsDerivationAlong φ G) :
    IsDerivationAlong φ (fun x => F x + G x) :=
  ⟨fun x y => by dsimp only; rw [hF.1, hG.1]; ring, fun x y => by dsimp only; rw [hF.2, hG.2]; ring⟩

theorem IsDerivationAlong.const_mul (hF : IsDerivationAlong φ F) (c : B) : IsDerivationAlong φ (fun x => c * F x) :=
  ⟨fun x y => by dsimp only; rw [hF.1]; ring, fun x y => by dsimp only; rw [hF.2]; ring⟩

theorem isDerivationAlong_sum {ι : Type*} (s : Finset ι) (Fs : ι → A → B) (h : ∀ i, IsDerivationAlong φ (Fs i)) :
    IsDerivationAlong φ (fun x => ∑ i ∈ s, Fs i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem IsDerivationAlong.eq_zero_of_isLocalization {P : Type*} [CommRing P] [Algebra P A] (S : Submonoid P)
    [IsLocalization S A] (hF : IsDerivationAlong φ F) (h0 : ∀ p, F (algebraMap P A p) = 0) (x : A) :
    F x = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S x
  have e := hF.2 (IsLocalization.mk' A a s) (algebraMap P A s)
  rw [IsLocalization.mk'_spec, h0, h0, mul_zero, zero_add] at e
  have hu : IsUnit (φ (algebraMap P A s)) := (IsLocalization.map_units A s).map φ
  exact (hu.mul_right_eq_zero).mp e.symm

theorem IsDerivationAlong.apply_algebraMap_polynomial {M : Type u} [CommRing M] [Algebra M[X] A] (hF : IsDerivationAlong φ F)
    (h0 : ∀ a : M, F (algebraMap M[X] A (C a)) = 0) (p : M[X]) :
    F (algebraMap M[X] A p) = φ (algebraMap M[X] A (derivative p)) * F (algebraMap M[X] A X) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [RingHom.map_add, hF.1, hp, hq, derivative_add, RingHom.map_add, RingHom.map_add]; ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, hF.2, h0, mul_zero, add_zero, derivative_C_mul_X_pow]
    cases n with
    | zero => simp [hF.map_one]
    | succ n =>
      rw [_root_.map_pow, hF.map_pow (algebraMap M[X] A X) n]
      simp only [_root_.map_mul, _root_.map_pow, Nat.add_sub_cancel, C_mul, _root_.map_natCast]
      push_cast
      ring

end phider

section beta

variable {M : Type u} [CommRing M] (Δ : DerivationDatum M) (h : M[X]) (Db : Fin (Δ.rank + 1) → IntDerivation (AwayDerivative h))
  (Dq : Fin Δ.rank → IntDerivation (StandardEtaleQuotient h))

abbrev awayDerivativeMap : M[X] →+* AwayDerivative h := algebraMap M[X] (AwayDerivative h)

abbrev etaleQuotientMap : AwayDerivative h →+* StandardEtaleQuotient h := Ideal.Quotient.mk _

abbrev invDerivative : AwayDerivative h := IsLocalization.mk' (AwayDerivative h) (1 : M[X]) ⟨derivative h, Submonoid.mem_powers _⟩

theorem invDerivative_mul : invDerivative h * awayDerivativeMap h (derivative h) = 1 := by
  rw [IsLocalization.mk'_spec]; simp

theorem algebraMap_awayDerivative_eq (a : M) : algebraMap M (AwayDerivative h) a = awayDerivativeMap h (C a) := by
  rw [IsScalarTower.algebraMap_apply M M[X] (AwayDerivative h)]; rfl

theorem algebraMap_etaleQuotient_eq (a : M) : algebraMap M (StandardEtaleQuotient h) a = etaleQuotientMap h (awayDerivativeMap h (C a)) := by
  rw [← algebraMap_awayDerivative_eq]; rfl

theorem standardEtaleDatum_sum_fin_rank {N : Type*} [AddCommMonoid N] (F : Fin (standardEtaleDatum Δ h Db).rank → N) :
    ∑ i, F i = ∑ i : Fin Δ.rank, F i.castSucc + F (Fin.last Δ.rank) := Fin.sum_univ_castSucc F

theorem standardEtaleDatum_structureConst (i j k : Fin (Δ.rank + 1)) :
    (standardEtaleDatum Δ h Db).structConst i j k = awayDerivativeMap h ((polynomialDatum Δ 0).structConst i j k) := by
  simp only [standardEtaleDatum, polynomialDatum]
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction k using Fin.lastCases with
      | last => simp
      | cast k => simp [algebraMap_awayDerivative_eq]

variable {Δ h Db Dq}

theorem standardEtaleDatum_derivation_awayDerivativeMap (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (hc : ∀ (i : Fin Δ.rank) (p : M[X]), Db i.castSucc (awayDerivativeMap h p) = awayDerivativeMap h (derivationCoeffwise (Δ.derivation i) p))
    (k : Fin (Δ.rank + 1)) (p : M[X]) : Db k (awayDerivativeMap h p) = awayDerivativeMap h ((polynomialDatum Δ 0).derivation k p) := by
  induction k using Fin.lastCases with
  | last => rw [hl, polynomialDatum_derivation_last]
  | cast k => rw [hc, polynomialDatum_derivation_castSucc]

set_option maxHeartbeats 900000 in
theorem standardEtaleDatum_isLieDatum (hΔ : Δ.IsLieDatum)
    (hl : ∀ p : M[X], Db (Fin.last Δ.rank) (awayDerivativeMap h p) = awayDerivativeMap h (derivative p))
    (hc : ∀ (i : Fin Δ.rank) (p : M[X]), Db i.castSucc (awayDerivativeMap h p) = awayDerivativeMap h (derivationCoeffwise (Δ.derivation i) p)) :
    (standardEtaleDatum Δ h Db).IsLieDatum := by
  haveI := hΔ.1
  refine ⟨?_, ?_, act_brk_of_commutators _ ?_⟩
  · exact IsLocalization.isNoetherianRing (Submonoid.powers (derivative h)) (AwayDerivative h) inferInstance
  · intro n hn
    have := (hΔ.2.1 n hn).map (algebraMap M (AwayDerivative h))
    simpa using this
  · intro i j f
    have hE : IsDerivationAlong (RingHom.id _) (fun x => (Db i (Db j x) - Db j (Db i x)) -
        ∑ k, (standardEtaleDatum Δ h Db).structConst i j k * Db k x) :=
      (isDerivationAlong_commutator (Db i) (Db j)).sub
        (isDerivationAlong_sum _ _ (fun k => (isDerivationAlong_derivation (Db k)).const_mul _))
    have := hE.eq_zero_of_isLocalization (Submonoid.powers (derivative h)) (fun p => by
      show (Db i (Db j (awayDerivativeMap h p)) - Db j (Db i (awayDerivativeMap h p))) -
        ∑ k, (standardEtaleDatum Δ h Db).structConst i j k * Db k (awayDerivativeMap h p) = 0
      simp only [standardEtaleDatum_derivation_awayDerivativeMap hl hc, standardEtaleDatum_structureConst, ← _root_.map_mul, ← RingHom.map_sub, ← RingHom.map_finsetSum]
      rw [polynomialDatum_derivation_commutator Δ 0 hΔ i j p]
      exact (congrArg (awayDerivativeMap h) (sub_eq_zero.mpr rfl)).trans (_root_.map_zero _)) f
    exact sub_eq_zero.mp this

theorem derivation_etaleQuotient_eq_zero {G : StandardEtaleQuotient h → StandardEtaleQuotient h} (hG : IsDerivationAlong (RingHom.id _) G)
    (h0 : ∀ a : M, G (algebraMap M (StandardEtaleQuotient h) a) = 0) (y : StandardEtaleQuotient h) : G y = 0 := by
  have hF : IsDerivationAlong (etaleQuotientMap h) (fun x => G (etaleQuotientMap h x)) :=
    ⟨fun x y => by dsimp only; rw [RingHom.map_add, hG.1], fun x y => by dsimp only; rw [_root_.map_mul, hG.2]; rfl⟩
  have hC : ∀ a : M, G (etaleQuotientMap h (awayDerivativeMap h (C a))) = 0 := fun a => by rw [← algebraMap_etaleQuotient_eq]; exact h0 a
  have hX : G (etaleQuotientMap h (awayDerivativeMap h X)) = 0 := by
    have e := hF.apply_algebraMap_polynomial hC h
    have hz : etaleQuotientMap h (awayDerivativeMap h h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simp only [hz] at e
    rw [hG.map_zero] at e
    have hu : IsUnit (etaleQuotientMap h (awayDerivativeMap h (derivative h))) :=
      (IsLocalization.Away.algebraMap_isUnit (derivative h)).map _
    exact (hu.mul_right_eq_zero).mp e.symm
  have hA : ∀ x, G (etaleQuotientMap h x) = 0 := hF.eq_zero_of_isLocalization (Submonoid.powers (derivative h))
    (fun p => by rw [hF.apply_algebraMap_polynomial hC p, hX, mul_zero])
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact hA x

theorem baseChange_etaleQuotient_isLieDatum (hΔ : Δ.IsLieDatum) (hq : Δ.CompatibleDerivations (algebraMap M (StandardEtaleQuotient h)) Dq) :
    (Δ.baseChange (algebraMap M (StandardEtaleQuotient h)) Dq).IsLieDatum := by
  haveI := hΔ.1
  refine ⟨?_, ?_, act_brk_of_commutators _ ?_⟩
  · show IsNoetherianRing (StandardEtaleQuotient h)
    haveI : IsNoetherianRing (AwayDerivative h) :=
      IsLocalization.isNoetherianRing (Submonoid.powers (derivative h)) (AwayDerivative h) inferInstance
    infer_instance
  · intro n hn
    have := (hΔ.2.1 n hn).map (algebraMap M (StandardEtaleQuotient h))
    simpa using this
  · intro (i : Fin Δ.rank) (j : Fin Δ.rank) f
    show Dq i (Dq j f) - Dq j (Dq i f) = ∑ k : Fin Δ.rank, algebraMap M (StandardEtaleQuotient h) (Δ.structConst i j k) * Dq k f
    have hE : IsDerivationAlong (RingHom.id _) (fun x => (Dq i (Dq j x) - Dq j (Dq i x)) -
        ∑ k, algebraMap M (StandardEtaleQuotient h) (Δ.structConst i j k) * Dq k x) :=
      (isDerivationAlong_commutator (Dq i) (Dq j)).sub
        (isDerivationAlong_sum _ _ (fun k => (isDerivationAlong_derivation (Dq k)).const_mul _))
    have := derivation_etaleQuotient_eq_zero hE (fun a => by
      show (Dq i (Dq j _) - Dq j (Dq i _)) - ∑ k, algebraMap M (StandardEtaleQuotient h) (Δ.structConst i j k) * Dq k _ = 0
      have hq' : ∀ k f, Dq k (algebraMap M (StandardEtaleQuotient h) f) = algebraMap M (StandardEtaleQuotient h) (Δ.derivation k f) := hq
      simp only [hq', ← _root_.map_mul, ← RingHom.map_sub, ← RingHom.map_finsetSum]
      rw [commutators_of_act_brk Δ hΔ.2.2 i j a]
      exact (congrArg _ (sub_eq_zero.mpr rfl)).trans (_root_.map_zero _)) f
    exact sub_eq_zero.mp this

end beta

end Foliation.AllRanks.Resolution

end
