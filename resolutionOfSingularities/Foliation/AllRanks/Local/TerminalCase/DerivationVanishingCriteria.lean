import Mathlib
import Foliation.AllRanks.Local.TerminalCase.TaylorMapOfResidueField
import Foliation.AllRanks.Local.Slicing.PowerSeriesSubstitution
import Foliation.CodimOne.Local.DerivationExponentialFlowOnCompletion
import Foliation.CodimOne.Local.Statement.AdmissibleRingsAndCharts
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open MvPowerSeries IsLocalRing

set_option linter.style.haveILetI false

section PS

variable {K : Type*} [Field K]

theorem constantCoeff_substHom {V W : Type*} [Fintype V] [Fintype W] {b : V → MvPowerSeries W K}
    (hb : ∀ v, b v ∈ CodimOne.Local.varsIdeal W K) (f : MvPowerSeries V K) :
    constantCoeff (Slicing.powerSeriesSubstHom (MvPowerSeries.C) hb f) = constantCoeff f := by
  have h1 : f - MvPowerSeries.C (constantCoeff f) ∈ CodimOne.Local.varsIdeal V K ^ 1 := by
    rw [CodimOne.Local.mem_varsIdeal_pow_iff]
    intro n hn
    have : n = 0 := by
      have : Finsupp.degree n = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff n).1 this
    subst this
    simp
  have h2 : Slicing.powerSeriesSubstHom (MvPowerSeries.C) hb (f - MvPowerSeries.C (constantCoeff f)) ∈
      CodimOne.Local.varsIdeal W K ^ 1 := by
    rw [Slicing.powerSeriesSubstHom_apply]; exact Slicing.powerSeriesSubst_mem_pow (σ := MvPowerSeries.C) hb 1 h1
  rw [map_sub, Slicing.powerSeriesSubstHom_C, CodimOne.Local.mem_varsIdeal_pow_iff] at h2
  have h3 := h2 0 (by simp)
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, sub_eq_zero] at h3
  exact h3

theorem coeff_single_one_mul_X {σ : Type*} [DecidableEq σ] (A : MvPowerSeries σ K) (s t : σ) :
    coeff (Finsupp.single s 1) (A * X t) = if t = s then constantCoeff A else 0 := by
  rw [X, coeff_mul_monomial, _root_.mul_one]
  by_cases h : t = s
  · subst h
    simp
  · rw [if_neg, if_neg h]
    intro hle
    have := hle t
    simp [Finsupp.single_apply, h] at this

theorem mem_maximalIdeal_of_linear_sum_mem_sq {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : Type*} [Fintype ι] (e : ι → σ)
    (he : Function.Injective e) (A : ι → MvPowerSeries σ K)
    (hA : ∑ v, A v * X (e v) ∈ maximalIdeal (MvPowerSeries σ K) ^ 2) : ∀ v, A v ∈ maximalIdeal (MvPowerSeries σ K) := by
  classical
  intro v
  rw [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at hA
  have hA' : ∑ v, A v * X (e v) ∈ CodimOne.Local.varsIdeal σ K ^ 2 := hA
  rw [CodimOne.Local.mem_varsIdeal_pow_iff] at hA'
  have h := hA' (Finsupp.single (e v) 1) (by simp)
  rw [map_sum] at h
  simp only [coeff_single_one_mul_X, he.eq_iff] at h
  rw [Finset.sum_ite_eq' Finset.univ v (fun w => constantCoeff (A w))] at h
  simp only [Finset.mem_univ, if_true] at h
  exact mem_maximalIdeal_iff_constantCoeff_eq_zero (K := K) _ |>.2 h

end PS

section Kappa

variable {k κ : Type*} [Field k] [CharZero k] [Field κ] [Algebra k κ] {d : ℕ} (tt : Fin d → κ)

def toDualNumbers {A : Type*} [CommRing A] (T : κ →+* A) (g : κ → A) (hadd : ∀ a b, g (a + b) = g a + g b)
    (hmul : ∀ a b, g (a * b) = T a * g b + T b * g a) (h0 : g 0 = 0) (h1 : g 1 = 0) :
    κ →+* TrivSqZeroExt A A where
  toFun c := TrivSqZeroExt.inl (T c) + TrivSqZeroExt.inr (g c)
  map_one' := by rw [map_one, h1, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
  map_zero' := by rw [map_zero, h0, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_zero]
  map_add' a b := by
    rw [map_add, hadd, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  map_mul' a b := by
    ext
    · simp
    · simp [hmul]
      ring

theorem derivation_eq_zero_of_finite_over_transcendence [FiniteDimensional (transcendenceSubfield k tt) κ] {A : Type*} [CommRing A] (T : κ →+* A)
    {L : Type*} [Field L] (ρ : A →+* L) (hρ : ∀ x, ρ x ≠ 0 → IsUnit x) (hinj : Function.Injective (ρ.comp T))
    (g : κ → A) (hadd : ∀ a b, g (a + b) = g a + g b) (hmul : ∀ a b, g (a * b) = T a * g b + T b * g a)
    (hk : ∀ c : k, g (algebraMap k κ c) = 0) (htt : ∀ q, g (tt q) = 0) : ∀ c, g c = 0 := by
  classical
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  set F := transcendenceSubfield k tt with hFdef
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have h0 : g 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  have h1 : g 1 = 0 := by
    have := hmul 1 1
    rw [_root_.mul_one, map_one, _root_.one_mul] at this
    have h2 : g 1 + g 1 = g 1 := this.symm
    exact left_eq_add.1 h2.symm

  let S : IntermediateField k κ :=
    { carrier := {c | g c = 0}
      mul_mem' := fun {a b} ha hb => by
        show g (a * b) = 0
        rw [hmul, show g a = 0 from ha, show g b = 0 from hb, MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero]
      one_mem' := h1
      add_mem' := fun {a b} ha hb => by
        show g (a + b) = 0
        rw [hadd, show g a = 0 from ha, show g b = 0 from hb, add_zero]
      zero_mem' := h0
      algebraMap_mem' := hk
      inv_mem' := fun a ha => by
        show g a⁻¹ = 0
        by_cases ha0 : a = 0
        · rw [ha0, inv_zero]; exact h0
        · have e := hmul a a⁻¹
          rw [mul_inv_cancel₀ ha0, h1, show g a = 0 from ha, MulZeroClass.mul_zero, add_zero] at e
          have hu : IsUnit (T a) := (IsUnit.mk0 a ha0).map T
          exact (hu.mul_right_eq_zero).1 e.symm }
  have hFS : F ≤ S := by
    rw [hFdef, IntermediateField.adjoin_le_iff]
    rintro _ ⟨q, rfl⟩
    exact htt q
  have hgF : ∀ a : F, g (a : κ) = 0 := fun a => hFS a.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F κ
  have hint : IsIntegral F α := .of_finite _ _
  let Φ := toDualNumbers T g hadd hmul h0 h1
  have hΦ : ∀ c, Φ c = TrivSqZeroExt.inl (T c) + TrivSqZeroExt.inr (g c) := fun c => rfl
  let h : F →+* A := T.comp (F.val.toRingHom)
  let iL : A →+* TrivSqZeroExt A A := TrivSqZeroExt.inlHom A A
  have hΦF : Φ.comp (algebraMap F κ) = iL.comp h := by
    ext a
    · simp [hΦ, h, iL, hgF a]
    · simp [hΦ, h, iL, hgF a]
  set f := minpoly F α with hf
  have hsep : f.Separable := Algebra.IsSeparable.isSeparable F α
  have hinl : ∀ (Q : Polynomial A) (x : A), (Q.map iL).eval (iL x) = iL (Q.eval x) := by
    intro Q x
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have key : Φ (Polynomial.aeval α f) =
      iL ((f.map h).eval (T α)) + iL ((f.map h).derivative.eval (T α)) * TrivSqZeroExt.inr (g α) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hΦF, ← Polynomial.eval_map, ← Polynomial.map_map, hΦ,
      Polynomial.eval_add_of_sq_eq_zero _ _ _ (by rw [sq, TrivSqZeroExt.inr_mul_inr]), Polynomial.derivative_map]
    show Polynomial.eval (iL (T α)) _ + Polynomial.eval (iL (T α)) _ * _ = _
    rw [hinl, hinl]
  rw [minpoly.aeval, map_zero] at key
  have hsnd := congrArg TrivSqZeroExt.snd key
  simp only [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, iL, TrivSqZeroExt.inlHom_apply,
    smul_eq_mul, zero_add, add_zero, MulZeroClass.mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, MulZeroClass.zero_mul] at hsnd
  have hu : IsUnit ((f.map h).derivative.eval (T α)) := by
    apply hρ
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂]
    have e : (ρ.comp h) = (ρ.comp T).comp (algebraMap F κ) := rfl
    rw [e, ← RingHom.comp_apply ρ T α, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def]
    intro h0'
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F α) ((map_eq_zero_iff _ hinj).1 h0')
  have hgα : g α = 0 := by
    have := hsnd.symm
    rcases hu.exists_left_inv with ⟨w, hw⟩
    have e2 := congrArg (fun x => w * x) this
    simp only [MulZeroClass.mul_zero] at e2
    rw [← _root_.mul_assoc, hw, _root_.one_mul] at e2
    exact e2
  have hαS : α ∈ IntermediateField.extendScalars hFS := (IntermediateField.mem_extendScalars _).2 hgα
  have htop : (⊤ : IntermediateField F κ) ≤ IntermediateField.extendScalars hFS := by
    rw [← hα]; exact IntermediateField.adjoin_simple_le_iff.2 hαS
  intro c
  exact (IntermediateField.mem_extendScalars _).1 (htop (IntermediateField.mem_top (x := c)))

end Kappa

section Hens

theorem derivation_eq_zero_of_isHenselizationAtOrigin {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {V : Type} [Fintype V] {y : V → R}
    (hH : CodimOne.Local.Statement.IsHenselizationAtOrigin κ R y) {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Ps : R →+* A)
    (hPs : ∀ v, Ps (y v) ∈ maximalIdeal A) (g : R → A) (hadd : ∀ a b, g (a + b) = g a + g b)
    (hmul : ∀ a b, g (a * b) = Ps a * g b + Ps b * g a) (hκ : ∀ c : κ, g (algebraMap κ R c) = 0)
    (hy0 : ∀ v, g (y v) = 0) : ∀ z, g z = 0 := by
  classical
  obtain ⟨hHL, hy, hspan, hUP⟩ := hH
  obtain ⟨φ, -, -⟩ := hUP κ (fun _ => (0 : κ)) (fun _ => Ideal.zero_mem _)
  have h0 : g 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this

  have hpoly : ∀ q : MvPolynomial V κ, g (MvPolynomial.aeval y q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C]; exact hκ c
    | add p q hp hq => rw [map_add, hadd, hp, hq, add_zero]
    | mul_X p v hp => rw [map_mul, MvPolynomial.aeval_X, hmul, hp, hy0, MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero]

  have h1 : maximalIdeal R ≤ Ideal.comap Ps (maximalIdeal A) := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    exact hPs v
  have hpow : ∀ n, maximalIdeal R ^ n ≤ Ideal.comap Ps (maximalIdeal A ^ n) := fun n =>
    le_trans (Ideal.pow_right_mono h1 n) (Ideal.le_comap_pow _ n)

  have hg : ∀ n, ∀ w ∈ maximalIdeal R ^ (n + 1), g w ∈ maximalIdeal A ^ n := by
    intro n
    induction n with
    | zero => intro w _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro w hw
      rw [pow_succ'] at hw
      refine Submodule.mul_induction_on hw (fun a ha b hb => ?_) (fun x z hx hz => ?_)
      · rw [hmul]
        refine add_mem ?_ ?_
        · rw [pow_succ']
          exact Ideal.mul_mem_mul (h1 ha) (ih b hb)
        · exact Ideal.mul_mem_right _ _ (hpow (n + 1) hb)
      · rw [hadd]; exact add_mem hx hz
  intro z
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hmem : g z ∈ ⨅ n : ℕ, maximalIdeal A ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    obtain ⟨q, hq⟩ := CodimOne.Local.exists_polynomial_approximation_mod_maximalIdeal_pow φ hy hspan (n + 1) z
    have e : g z = g (z - MvPolynomial.aeval y q) + g (MvPolynomial.aeval y q) := by
      rw [← hadd, sub_add_cancel]
    rw [e, hpoly, add_zero]
    exact hg n _ hq
  rw [hK, Ideal.mem_bot] at hmem
  exact hmem

end Hens

end Foliation.AllRanks.Local.TerminalCase
