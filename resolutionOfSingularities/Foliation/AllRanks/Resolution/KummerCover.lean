import Foliation.AllRanks.Resolution.BlowupChartDatumIsDatum

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

namespace KummerCover

open Resolution

variable {M : Type u} [CommRing M] (n : ℕ) (F : M)

abbrev kummerPoly : M[X] := X ^ n - Polynomial.C F

abbrev KummerAlgebra := AdjoinRoot (kummerPoly n F)

lemma root_pow_eq_of : AdjoinRoot.root (kummerPoly n F) ^ n = AdjoinRoot.of (kummerPoly n F) F := by
  have h := AdjoinRoot.eval₂_root (kummerPoly n F)
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

lemma isUnit_root (hn : n ≠ 0) (hF : IsUnit F) : IsUnit (AdjoinRoot.root (kummerPoly n F)) := by
  have h : IsUnit (AdjoinRoot.root (kummerPoly n F) ^ n) := by
    rw [root_pow_eq_of]; exact hF.map _
  exact (isUnit_pow_iff hn).mp h

lemma isUnit_natCast (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : M)) (hn : n ≠ 0) : IsUnit ((n : ℕ) : KummerAlgebra n F) := by
  have h := (hu n hn).map (AdjoinRoot.of (kummerPoly n F))
  simpa using h

lemma derivation_ext_of_eq_on_base (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : M)) (hn : n ≠ 0) (hF : IsUnit F)
    (E1 E2 : IntDerivation (KummerAlgebra n F)) (h : ∀ f, E1 (AdjoinRoot.of (kummerPoly n F) f) = E2 (AdjoinRoot.of (kummerPoly n F) f)) :
    E1 = E2 := by
  have hs : E1 (AdjoinRoot.root (kummerPoly n F)) = E2 (AdjoinRoot.root (kummerPoly n F)) := by
    have e1 := BlowupChartRing.der_pow E1 (AdjoinRoot.root (kummerPoly n F)) n
    have e2 := BlowupChartRing.der_pow E2 (AdjoinRoot.root (kummerPoly n F)) n
    rw [root_pow_eq_of] at e1 e2
    rw [h, e2] at e1
    have hU : IsUnit (((n : ℕ) : KummerAlgebra n F) * AdjoinRoot.root (kummerPoly n F) ^ (n - 1)) :=
      (isUnit_natCast n F hu hn).mul ((isUnit_root n F hn hF).pow _)
    exact (hU.mul_left_cancel e1).symm
  have hh : BlowupChartRing.dualNumberHomOfDer E1 = BlowupChartRing.dualNumberHomOfDer E2 := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun a => ?_
      simp only [RingHom.comp_apply]
      ext <;> simp [BlowupChartRing.dualNumberHomOfDer, h]
    · ext <;> simp [BlowupChartRing.dualNumberHomOfDer, hs]
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [← BlowupChartRing.dualNumberHomOfDer_snd E1, ← BlowupChartRing.dualNumberHomOfDer_snd E2, hh]

def toDualNumber (D : IntDerivation M) : M →+* DualNumber (KummerAlgebra n F) where
  toFun f := TrivSqZeroExt.inl (AdjoinRoot.of (kummerPoly n F) f) +
    TrivSqZeroExt.inr (AdjoinRoot.of (kummerPoly n F) (D f))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [BlowupChartRing.der_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma toDualNumber_fst (D : IntDerivation M) (f : M) : (toDualNumber n F D f).fst = AdjoinRoot.of (kummerPoly n F) f := by
  simp [toDualNumber]

lemma toDualNumber_snd (D : IntDerivation M) (f : M) : (toDualNumber n F D f).snd = AdjoinRoot.of (kummerPoly n F) (D f) := by
  simp [toDualNumber]

section ext
variable {n F} (hnu : IsUnit ((n : ℕ) : KummerAlgebra n F)) (hr : IsUnit (AdjoinRoot.root (kummerPoly n F)))

def rootDerivative (D : IntDerivation M) : KummerAlgebra n F :=
  AdjoinRoot.of (kummerPoly n F) (D F) * ((hnu.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) *
    ((hr.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) ^ (n - 1)

def rootDual (D : IntDerivation M) : DualNumber (KummerAlgebra n F) :=
  TrivSqZeroExt.inl (AdjoinRoot.root (kummerPoly n F)) + TrivSqZeroExt.inr (rootDerivative hnu hr D)

lemma rootDual_pow (D : IntDerivation M) : rootDual hnu hr D ^ n = toDualNumber n F D F := by
  ext
  · rw [TrivSqZeroExt.fst_pow, toDualNumber_fst]
    simp only [rootDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    exact root_pow_eq_of n F
  · rw [TrivSqZeroExt.snd_pow, toDualNumber_snd]
    simp only [rootDual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, rootDerivative,
      nsmul_eq_mul, smul_eq_mul, Nat.pred_eq_sub_one]
    have h1 : ((n : ℕ) : KummerAlgebra n F) * ((hnu.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) = 1 := by
      have := hnu.mul_val_inv
      simpa using this
    have h2 : AdjoinRoot.root (kummerPoly n F) ^ (n - 1) * ((hr.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) ^ (n - 1) = 1 := by
      rw [← mul_pow, hr.mul_val_inv, one_pow]
    calc ((n : ℕ) : KummerAlgebra n F) * (AdjoinRoot.root (kummerPoly n F) ^ (n - 1) *
          (AdjoinRoot.of (kummerPoly n F) (D F) * ((hnu.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) *
            ((hr.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) ^ (n - 1)))
        = AdjoinRoot.of (kummerPoly n F) (D F) * (((n : ℕ) : KummerAlgebra n F) * ((hnu.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F)) *
          (AdjoinRoot.root (kummerPoly n F) ^ (n - 1) * ((hr.unit⁻¹ : (KummerAlgebra n F)ˣ) : KummerAlgebra n F) ^ (n - 1)) := by ring
      _ = AdjoinRoot.of (kummerPoly n F) (D F) := by rw [h1, h2, mul_one, mul_one]

lemma kummerPoly_eval_rootDual (D : IntDerivation M) : (kummerPoly n F).eval₂ (toDualNumber n F D) (rootDual hnu hr D) = 0 := by
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, rootDual_pow, sub_self]

def liftToDualNumber (D : IntDerivation M) : KummerAlgebra n F →+* DualNumber (KummerAlgebra n F) :=
  AdjoinRoot.lift (toDualNumber n F D) (rootDual hnu hr D) (kummerPoly_eval_rootDual hnu hr D)

lemma liftToDualNumber_of (D : IntDerivation M) (f : M) : liftToDualNumber hnu hr D (AdjoinRoot.of (kummerPoly n F) f) = toDualNumber n F D f := by
  rw [liftToDualNumber, AdjoinRoot.lift_of]

lemma liftToDualNumber_fst (D : IntDerivation M) (a : KummerAlgebra n F) : (liftToDualNumber hnu hr D a).fst = a := by
  have h : ((TrivSqZeroExt.fstHom (KummerAlgebra n F) (KummerAlgebra n F) (KummerAlgebra n F)).toRingHom.comp (liftToDualNumber hnu hr D)) =
      RingHom.id (KummerAlgebra n F) := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun f => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, liftToDualNumber_of, toDualNumber_fst, RingHom.id_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, liftToDualNumber, AdjoinRoot.lift_root, RingHom.id_apply, rootDual,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  have := congrArg (fun φ : KummerAlgebra n F →+* KummerAlgebra n F => φ a) h
  simpa using this

def extendDerivation (D : IntDerivation M) : IntDerivation (KummerAlgebra n F) := derivationOfDualNumberHom (liftToDualNumber hnu hr D) (liftToDualNumber_fst hnu hr D)

lemma extendDerivation_of (D : IntDerivation M) (f : M) : extendDerivation hnu hr D (AdjoinRoot.of (kummerPoly n F) f) = AdjoinRoot.of (kummerPoly n F) (D f) := by
  rw [extendDerivation, derivationOfDualNumberHom_apply, liftToDualNumber_of, toDualNumber_snd]

end ext

lemma extendDerivation_commutator (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) {n : ℕ} {F : M} (hn0 : n ≠ 0) (hF : IsUnit F)
    (hnu : IsUnit ((n : ℕ) : KummerAlgebra n F)) (hr : IsUnit (AdjoinRoot.root (kummerPoly n F))) (i j : Fin Δ.rank) (g : KummerAlgebra n F) :
    extendDerivation hnu hr (Δ.derivation i) (extendDerivation hnu hr (Δ.derivation j) g) - extendDerivation hnu hr (Δ.derivation j) (extendDerivation hnu hr (Δ.derivation i) g) =
      ∑ k, algebraMap M (KummerAlgebra n F) (Δ.structConst i j k) * extendDerivation hnu hr (Δ.derivation k) g := by
  have hu := hD.2.1
  rw [AdjoinRoot.algebraMap_eq]
  let E : IntDerivation (KummerAlgebra n F) := derivationOfAddLeibniz
    (fun g => extendDerivation hnu hr (Δ.derivation i) (extendDerivation hnu hr (Δ.derivation j) g) - extendDerivation hnu hr (Δ.derivation j) (extendDerivation hnu hr (Δ.derivation i) g) -
      ∑ k, AdjoinRoot.of (kummerPoly n F) (Δ.structConst i j k) * extendDerivation hnu hr (Δ.derivation k) g)
    (fun a b => by
      simp only [_root_.map_add, mul_add, Finset.sum_add_distrib]; ring)
    (fun a b => by
      simp only [BlowupChartRing.der_mul, _root_.map_add]
      have : ∑ k, AdjoinRoot.of (kummerPoly n F) (Δ.structConst i j k) * (a * extendDerivation hnu hr (Δ.derivation k) b +
          b * extendDerivation hnu hr (Δ.derivation k) a) =
          a * ∑ k, AdjoinRoot.of (kummerPoly n F) (Δ.structConst i j k) * extendDerivation hnu hr (Δ.derivation k) b +
          b * ∑ k, AdjoinRoot.of (kummerPoly n F) (Δ.structConst i j k) * extendDerivation hnu hr (Δ.derivation k) a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this]; ring)
  have hE0 : E = 0 := by
    apply derivation_ext_of_eq_on_base n F hu hn0 hF
    intro f
    rw [derivationOfAddLeibniz_apply]
    simp only [extendDerivation_of, Derivation.zero_apply]
    have hc := commutators_of_act_brk Δ hD.2.2 i j f
    rw [← _root_.map_sub, hc, _root_.map_sum]
    simp only [_root_.map_mul, sub_self]
  have := congrArg (fun D : IntDerivation (KummerAlgebra n F) => D g) hE0
  simp only [E, derivationOfAddLeibniz_apply, Derivation.zero_apply] at this
  exact sub_eq_zero.mp this

end KummerCover

open KummerCover in
theorem kummerCover_extension_unique_and_isLieDatum : AdjoinUnitRootIsDatum'.{u} := by
  intro M _ Δ n hD hn F hF
  have hn0 : n ≠ 0 := by omega
  have hu := hD.2.1
  have hnu := isUnit_natCast n F hu hn0
  have hr := isUnit_root n F hn0 hF
  have halg : algebraMap M (AdjoinRoot (X ^ n - Polynomial.C F : M[X])) = AdjoinRoot.of (kummerPoly n F) :=
    AdjoinRoot.algebraMap_eq _
  refine ⟨fun i => extendDerivation hnu hr (Δ.derivation i), ?_, ?_, ?_⟩
  · intro i f
    rw [halg]
    exact extendDerivation_of hnu hr (Δ.derivation i) f
  · intro D1' h1
    funext i
    apply derivation_ext_of_eq_on_base n F hu hn0 hF
    intro f
    have a1 := h1 i f
    rw [halg] at a1
    rw [a1, extendDerivation_of]
  · refine ⟨?_, ?_, ?_⟩
    · have := hD.1
      show IsNoetherianRing (AdjoinRoot (X ^ n - Polynomial.C F : M[X]))
      unfold AdjoinRoot
      infer_instance
    · intro m hm
      have h := (hu m hm).map (AdjoinRoot.of (kummerPoly n F))
      simpa using h
    · apply act_brk_of_commutators
      intro i j g
      exact extendDerivation_commutator Δ hD hn0 hF hnu hr i j g

end Foliation.AllRanks.Resolution

end
