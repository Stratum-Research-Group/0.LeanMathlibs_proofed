import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse
import Foliation.AllRanks.Resolution.DerivationsOnPolynomials
import Foliation.AllRanks.Resolution.ChartRingTransformLemmas
import Foliation.AllRanks.Resolution.ChartOverLowerInvariant

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

set_option backward.isDefEq.respectTransparency false

namespace LocalizedChart

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

lemma ls_hom_ext {T : Type*} [CommRing T] (j k : ci.AdjoinRadicalAway →+* T) (h1 : ∀ f, j (ci.toAdjoinRadicalAway f) = k (ci.toAdjoinRadicalAway f))
    (h2 : j ci.radical = k ci.radical) : j = k := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    have := h1 a
    rw [BlowupChartTransforms.ι_apply] at this
    exact this
  · have e : (Ideal.Quotient.mk (Ideal.span {ci.radicalPolynomial})) X = AdjoinRoot.root ci.radicalPolynomial := rfl
    simp only [RingHom.comp_apply, e]
    exact h2

def dualNumberHomOfDer {A : Type*} [CommRing A] (D : IntDerivation A) : A →+* DualNumber A where
  toFun a := TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring

lemma dualNumberHomOfDer_snd {A : Type*} [CommRing A] (D : IntDerivation A) (a : A) : (dualNumberHomOfDer D a).snd = D a := by
  simp [dualNumberHomOfDer]

lemma der_ext_of_ι_of_radical (D1 D2 : IntDerivation ci.AdjoinRadicalAway) (h1 : ∀ f, D1 (ci.toAdjoinRadicalAway f) = D2 (ci.toAdjoinRadicalAway f))
    (h2 : D1 ci.radical = D2 ci.radical) : D1 = D2 := by
  have hh : dualNumberHomOfDer D1 = dualNumberHomOfDer D2 := by
    apply ls_hom_ext ci
    · intro f; ext <;> simp [dualNumberHomOfDer, h1]
    · ext <;> simp [dualNumberHomOfDer, h2]
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [← dualNumberHomOfDer_snd D1, ← dualNumberHomOfDer_snd D2, hh]

lemma der_mul {A : Type*} [CommRing A] (D : IntDerivation A) (a b : A) : D (a * b) = a * D b + b * D a := by
  simpa using D.leibniz a b

lemma der_sub_apply {A : Type*} [CommRing A] (D1 D2 : IntDerivation A) (a : A) : (D1 - D2) a = D1 a - D2 a :=
  Derivation.sub_apply ..

lemma der_commutator_apply {A : Type*} [CommRing A] (D1 D2 : IntDerivation A) (a : A) :
    ⁅D1, D2⁆ a = D1 (D2 a) - D2 (D1 a) := Derivation.commutator_apply ..

lemma der_smul_apply {A : Type*} [CommRing A] (c : A) (D : IntDerivation A) (a : A) : (c • D) a = c * D a :=
  Derivation.smul_apply ..

lemma der_add_apply {A : Type*} [CommRing A] (D1 D2 : IntDerivation A) (a : A) : (D1 + D2) a = D1 a + D2 a :=
  Derivation.add_apply ..

lemma der_zero_apply {A : Type*} [CommRing A] (a : A) : (0 : IntDerivation A) a = 0 := rfl

lemma der_radical_pow_succ (D : IntDerivation ci.AdjoinRadicalAway) : ∀ n : ℕ,
    D (ci.radical ^ (n + 1)) = ((n + 1 : ℕ) : ci.AdjoinRadicalAway) * ci.radical ^ n * D ci.radical
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, der_mul, der_radical_pow_succ D n]
    push_cast
    ring

lemma der_eq_zero_of_ι (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (D : IntDerivation ci.AdjoinRadicalAway) (h : ∀ f, D (ci.toAdjoinRadicalAway f) = 0) : D = 0 := by
  apply der_ext_of_ι_of_radical ci D 0 (fun f => by rw [h f, der_zero_apply])
  have hpos : 0 < ci.denominator * ci.exponent := Nat.mul_pos (by omega) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, ci.denominator * ci.exponent = n + 1 := ⟨ci.denominator * ci.exponent - 1, by omega⟩
  have e := der_radical_pow_succ ci D n
  have e2 : D (ci.radical ^ (n + 1)) = 0 := by rw [← hn, BlowupChartTransforms.radical_pow, h]
  rw [e2] at e
  have hU : IsUnit (((n + 1 : ℕ) : ci.AdjoinRadicalAway) * ci.radical ^ n) := by
    refine IsUnit.mul ?_ ((BlowupChartTransforms.isUnit_radical ci).pow _)
    have := (hu (n + 1) (by omega)).map ci.toAdjoinRadicalAway
    simpa using this
  have : ((n + 1 : ℕ) : ci.AdjoinRadicalAway) * ci.radical ^ n * D ci.radical = ((n + 1 : ℕ) : ci.AdjoinRadicalAway) * ci.radical ^ n * 0 := by
    rw [← e]; ring
  simpa using hU.mul_left_cancel this

lemma algebraMap_ms_mem (a : ci.AdjoinRadical) : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway a ∈ ci.chartRing := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      have : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.mk ci.radicalPolynomial (Polynomial.C a)) = ci.toAdjoinRadicalAway a := by
        rw [BlowupChartTransforms.ι_apply]; rfl
      rw [this]; exact BlowupChartTransforms.ι_mem ci a
    | add p q hp hq => rw [RingHom.map_add, RingHom.map_add]; exact add_mem hp hq
    | monomial n a _ =>
      rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow]
      have h1 : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.mk ci.radicalPolynomial (Polynomial.C a)) = ci.toAdjoinRadicalAway a := by
        rw [BlowupChartTransforms.ι_apply]; rfl
      have h2 : algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway (AdjoinRoot.mk ci.radicalPolynomial X) = ci.radical := rfl
      rw [h1, h2]
      exact mul_mem (BlowupChartTransforms.ι_mem ci a) (pow_mem ci.radical_mem_chartRing _)

instance isLocalization_powers_radicalInChart : IsLocalization (Submonoid.powers ci.radicalInChart) ci.AdjoinRadicalAway where
  map_units y := by
    obtain ⟨y, n, rfl⟩ := y
    show IsUnit ((ci.radicalInChart ^ n : ci.chartRing) : ci.AdjoinRadicalAway)
    rw [SubmonoidClass.coe_pow]
    exact (BlowupChartTransforms.isUnit_radical ci).pow n
  surj z := by
    obtain ⟨⟨a, t⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) z
    obtain ⟨n, hn⟩ := t.2
    refine ⟨⟨⟨_, algebraMap_ms_mem ci a⟩, ⟨ci.radicalInChart ^ n, n, rfl⟩⟩, ?_⟩
    show z * ((ci.radicalInChart ^ n : ci.chartRing) : ci.AdjoinRadicalAway) = algebraMap ci.AdjoinRadical ci.AdjoinRadicalAway a
    rw [SubmonoidClass.coe_pow, ← hz, ← hn, _root_.map_pow]
    rfl
  exists_of_eq {x y} h := ⟨1, by rw [Subtype.ext h]⟩

variable (Δ : DerivationDatum M)

lemma der_sum_apply {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι) (D : ι → IntDerivation A) (x : A) :
    (∑ k ∈ s, D k) x = ∑ k ∈ s, D k x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, der_add_apply, ih]

def localizedDatum (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) : DerivationDatum ci.AdjoinRadicalAway := Δ.baseChange ci.toAdjoinRadicalAway Dt

lemma der_comm_apply_eq_sum (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hD : Δ.IsLieDatum)
    (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f))
    (i j : Fin Δ.rank) (g : ci.AdjoinRadicalAway) :
    Dt i (Dt j g) - Dt j (Dt i g) = ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) * Dt k g := by
  have hc := commutators_of_act_brk Δ hD.2.2 i j
  have hz := der_eq_zero_of_ι ci hD.2.1 hw hN (⁅Dt i, Dt j⁆ - ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) • Dt k) (by
    intro f
    rw [der_sub_apply, der_commutator_apply, der_sum_apply]
    simp only [der_smul_apply, hext]
    rw [← RingHom.map_sub, hc f, RingHom.map_finsetSum]
    simp only [_root_.map_mul, sub_self])
  have := congrArg (fun D : IntDerivation ci.AdjoinRadicalAway => D g) hz
  simp only [der_sub_apply, der_commutator_apply, der_sum_apply, der_smul_apply, der_zero_apply] at this
  exact sub_eq_zero.mp this

lemma isNoetherianRing_ls (hM : IsNoetherianRing M) (ci : BlowupChartData M r) : IsNoetherianRing ci.AdjoinRadicalAway := by
  have : IsNoetherianRing ci.AdjoinRadical := Ideal.Quotient.isNoetherianRing _
  exact IsLocalization.isNoetherianRing (Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) _ inferInstance

lemma isUnit_natCast_ls (hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M)) (ci : BlowupChartData M r) :
    ∀ n : ℕ, n ≠ 0 → IsUnit (n : ci.AdjoinRadicalAway) := by
  intro n hn
  have := (hu n hn).map ci.toAdjoinRadicalAway
  simpa using this

theorem isLieDatum_localizedDatum (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hD : Δ.IsLieDatum)
    (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) :
    (localizedDatum Δ ci Dt).IsLieDatum :=
  ⟨isNoetherianRing_ls hD.1 ci, isUnit_natCast_ls hD.2.1 ci, act_brk_of_commutators (localizedDatum Δ ci Dt) (der_comm_apply_eq_sum Δ ci Dt hD hw hN hext)⟩

theorem actionLocal_bracketLocal (ci : BlowupChartData M Δ.rank) (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hD : Δ.IsLieDatum)
    (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent) (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f))
    (A B : Fin Δ.rank → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (ci.bracketLocal Δ rfl Dt A B) g = ci.actionLocal Dt A (ci.actionLocal Dt B g) - ci.actionLocal Dt B (ci.actionLocal Dt A g) :=
  act_brk_of_commutators (localizedDatum Δ ci Dt) (der_comm_apply_eq_sum Δ ci Dt hD hw hN hext) A B g

end LocalizedChart

end Foliation.AllRanks.Resolution

end
