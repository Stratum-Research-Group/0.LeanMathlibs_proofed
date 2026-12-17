import Foliation.AllRanks.Resolution.ChartRingUnitsAndTransforms

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

def dualNumberSndAddHom {A : Type*} [CommRing A] (ψ : A →+* DualNumber A) : A →+ A :=
  AddMonoidHom.mk' (fun a => (ψ a).snd) (by intro a b; simp)

def derivationOfDualNumberHom {A : Type*} [CommRing A] (ψ : A →+* DualNumber A) (hψ : ∀ a, (ψ a).fst = a) :
    IntDerivation A where
  toFun a := (ψ a).snd
  map_add' a b := by simp
  map_smul' z a := by
    have := map_zsmul (dualNumberSndAddHom ψ) z a
    simpa [dualNumberSndAddHom] using this
  map_one_eq_zero' := by simp
  leibniz' a b := by
    show (ψ (a * b)).snd = a • (ψ b).snd + b • (ψ a).snd
    rw [_root_.map_mul, TrivSqZeroExt.snd_mul, hψ, hψ, op_smul_eq_mul]
    simp only [smul_eq_mul]
    ring

lemma derivationOfDualNumberHom_apply {A : Type*} [CommRing A] (ψ : A →+* DualNumber A) (hψ : ∀ a, (ψ a).fst = a)
    (a : A) : derivationOfDualNumberHom ψ hψ a = (ψ a).snd := rfl

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

def chartDualNumberHomOfDerivation (D : Derivation ℤ M M) : M →+* DualNumber ci.AdjoinRadicalAway where
  toFun f := TrivSqZeroExt.inl (ci.toAdjoinRadicalAway f) + TrivSqZeroExt.inr (ci.toAdjoinRadicalAway (D f))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [BlowupChartRing.der_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma chartDualNumberHomOfDerivation_fst (D : Derivation ℤ M M) (f : M) : (chartDualNumberHomOfDerivation ci D f).fst = ci.toAdjoinRadicalAway f := by simp [chartDualNumberHomOfDerivation]

lemma chartDualNumberHomOfDerivation_snd (D : Derivation ℤ M M) (f : M) : (chartDualNumberHomOfDerivation ci D f).snd = ci.toAdjoinRadicalAway (D f) := by simp [chartDualNumberHomOfDerivation]

section ext
variable (hu : IsUnit ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)

def derivationValueOnKummerRoot (D : Derivation ℤ M M) : ci.AdjoinRadicalAway :=
  ci.toAdjoinRadicalAway (D ci.radicand) * ((hu.unit⁻¹ : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway) * ci.radicalInv ^ (ci.denominator * ci.exponent - 1)

def kummerRootDualNumberLift (D : Derivation ℤ M M) : DualNumber ci.AdjoinRadicalAway :=
  TrivSqZeroExt.inl ci.radical + TrivSqZeroExt.inr (derivationValueOnKummerRoot ci hu D)

lemma kummerRootDualNumberLift_pow (D : Derivation ℤ M M) : kummerRootDualNumberLift ci hu D ^ (ci.denominator * ci.exponent) = chartDualNumberHomOfDerivation ci D ci.radicand := by
  ext
  · rw [TrivSqZeroExt.fst_pow, chartDualNumberHomOfDerivation_fst]
    simp only [kummerRootDualNumberLift, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    exact BlowupChartRing.radical_pow ci
  · rw [TrivSqZeroExt.snd_pow, chartDualNumberHomOfDerivation_snd]
    simp only [kummerRootDualNumberLift, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, derivationValueOnKummerRoot,
      nsmul_eq_mul, smul_eq_mul, Nat.pred_eq_sub_one]
    have h1 : ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) * ((hu.unit⁻¹ : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway) = 1 := by
      have := hu.mul_val_inv
      simpa using this
    have h2 : ci.radical ^ (ci.denominator * ci.exponent - 1) * ci.radicalInv ^ (ci.denominator * ci.exponent - 1) = 1 := by
      rw [← mul_pow, BlowupChartRing.radical_mul_radicalInv, one_pow]
    calc ((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) * (ci.radical ^ (ci.denominator * ci.exponent - 1) *
          (ci.toAdjoinRadicalAway (D ci.radicand) * ((hu.unit⁻¹ : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway) * ci.radicalInv ^ (ci.denominator * ci.exponent - 1)))
        = ci.toAdjoinRadicalAway (D ci.radicand) * (((ci.denominator * ci.exponent : ℕ) : ci.AdjoinRadicalAway) * ((hu.unit⁻¹ : ci.AdjoinRadicalAwayˣ) : ci.AdjoinRadicalAway)) *
          (ci.radical ^ (ci.denominator * ci.exponent - 1) * ci.radicalInv ^ (ci.denominator * ci.exponent - 1)) := by ring
      _ = ci.toAdjoinRadicalAway (D ci.radicand) := by rw [h1, h2, mul_one, mul_one]

lemma eval₂_kummerRootDualNumberLift_eq_zero (D : Derivation ℤ M M) : ci.radicalPolynomial.eval₂ (chartDualNumberHomOfDerivation ci D) (kummerRootDualNumberLift ci hu D) = 0 := by
  unfold BlowupChartData.radicalPolynomial
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, kummerRootDualNumberLift_pow, sub_self]

def kummerAlgebraDualNumberHom (D : Derivation ℤ M M) : ci.AdjoinRadical →+* DualNumber ci.AdjoinRadicalAway :=
  AdjoinRoot.lift (chartDualNumberHomOfDerivation ci D) (kummerRootDualNumberLift ci hu D) (eval₂_kummerRootDualNumberLift_eq_zero ci hu D)

lemma isUnit_kummerAlgebraDualNumberHom_root (D : Derivation ℤ M M) : IsUnit (kummerAlgebraDualNumberHom ci hu D (AdjoinRoot.root ci.radicalPolynomial)) := by
  rw [kummerAlgebraDualNumberHom, AdjoinRoot.lift_root, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp only [kummerRootDualNumberLift, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  exact BlowupChartRing.isUnit_radical ci

def laurentChartDualNumberHom (D : Derivation ℤ M M) : ci.AdjoinRadicalAway →+* DualNumber ci.AdjoinRadicalAway :=
  IsLocalization.Away.lift (AdjoinRoot.root ci.radicalPolynomial) (isUnit_kummerAlgebraDualNumberHom_root ci hu D)

lemma laurentChartDualNumberHom_ι (D : Derivation ℤ M M) (f : M) : laurentChartDualNumberHom ci hu D (ci.toAdjoinRadicalAway f) = chartDualNumberHomOfDerivation ci D f := by
  rw [BlowupChartRing.ι_apply, laurentChartDualNumberHom, IsLocalization.Away.lift_eq, kummerAlgebraDualNumberHom, AdjoinRoot.lift_of]

lemma laurentChartDualNumberHom_radical (D : Derivation ℤ M M) : laurentChartDualNumberHom ci hu D ci.radical = kummerRootDualNumberLift ci hu D := by
  rw [laurentChartDualNumberHom, BlowupChartData.radical, IsLocalization.Away.lift_eq, kummerAlgebraDualNumberHom, AdjoinRoot.lift_root]

lemma laurentChartDualNumberHom_fst (D : Derivation ℤ M M) (a : ci.AdjoinRadicalAway) : (laurentChartDualNumberHom ci hu D a).fst = a := by
  have h : ((TrivSqZeroExt.fstHom ci.AdjoinRadicalAway ci.AdjoinRadicalAway ci.AdjoinRadicalAway).toRingHom.comp (laurentChartDualNumberHom ci hu D)) =
      RingHom.id ci.AdjoinRadicalAway := by
    apply BlowupChartRing.ls_hom_ext ci
    · intro f
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, laurentChartDualNumberHom_ι, chartDualNumberHomOfDerivation_fst, RingHom.id_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, laurentChartDualNumberHom_radical, RingHom.id_apply, kummerRootDualNumberLift, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  have := congrArg (fun φ : ci.AdjoinRadicalAway →+* ci.AdjoinRadicalAway => φ a) h
  simpa using this

def derivationExtendToLaurentChart (D : Derivation ℤ M M) : IntDerivation ci.AdjoinRadicalAway := derivationOfDualNumberHom (laurentChartDualNumberHom ci hu D) (laurentChartDualNumberHom_fst ci hu D)

lemma derivationExtendToLaurentChart_ι (D : Derivation ℤ M M) (f : M) : derivationExtendToLaurentChart ci hu D (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (D f) := by
  rw [derivationExtendToLaurentChart, derivationOfDualNumberHom_apply, laurentChartDualNumberHom_ι, chartDualNumberHomOfDerivation_snd]

end ext

end

open Resolution in
theorem fieldsExtendUniquelyToChart : AnyUniverse.FieldsExtendUniquelyToChart.{u} := by
  intro M _ Δ r hr ci v hH
  subst hr
  obtain ⟨⟨_, hunit, _⟩, hw, hN, _⟩ := hH
  have hu := BlowupChartRing.isUnit_natCast_wN ci hunit hw hN
  refine ⟨⟨fun i => derivationExtendToLaurentChart ci hu (Δ.derivation i), ?_⟩, ?_, ?_⟩
  · intro i f
    simp only [Fin.cast_eq_self]
    exact derivationExtendToLaurentChart_ι ci hu (Δ.derivation i) f
  · intro Dt Dt' h1 h2
    funext i
    apply BlowupChartRing.der_ext_of_ι ci hunit hw hN
    intro f
    have a1 := h1 i f
    have a2 := h2 i f
    simp only [Fin.cast_eq_self] at a1 a2
    rw [a1, a2]
  · intro Dt _ i
    have e := BlowupChartRing.natCast_mul_radical_pow_mul_der_radical ci (Dt i)
    rw [← e, ← BlowupChartRing.radical_pow ci]
    have hn : ci.denominator * ci.exponent = (ci.denominator * ci.exponent - 1) + 1 := by
      have : 1 ≤ ci.denominator * ci.exponent := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    conv_lhs => rw [hn]
    conv_rhs => rw [hn]
    push_cast
    ring

end Foliation.AllRanks.Resolution
