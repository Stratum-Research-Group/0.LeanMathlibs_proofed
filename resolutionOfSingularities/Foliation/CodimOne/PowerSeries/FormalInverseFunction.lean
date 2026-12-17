import Mathlib
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.CodimOne.PowerSeries.OrderFiltration
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations
import Foliation.CodimOne.PowerSeries.AlgHomSubstitutionAndChainRule
import Foliation.CodimOne.PowerSeries.JacobianCriterion

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

lemma le_order_of_mem_maximalIdeal_pow (n : ℕ) (x : MvPowerSeries σ K)
    (hx : x ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) : (n : ℕ∞) ≤ x.order := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · refine le_trans ?_ le_order_mul
      have h1 : (1 : ℕ∞) ≤ a.order := one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_eq_zero_of_mem_maximalIdeal a ha)
      calc ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by push_cast; ring
        _ ≤ _ := add_le_add h1 (ih b hb)
    · exact le_trans (le_min ha hb) min_order_le_add

lemma coeff_eq_of_sub_mem_maximalIdeal_pow (n : ℕ) (x y : MvPowerSeries σ K)
    (h : x - y ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) (d : σ →₀ ℕ) (hd : d.degree < n) :
    coeff d x = coeff d y := by
  have := coeff_of_lt_order (f := x - y) (d := d)
    (lt_of_lt_of_le (by exact_mod_cast hd) (le_order_of_mem_maximalIdeal_pow n _ h))
  rwa [map_sub, sub_eq_zero] at this

lemma constantCoeff_subst_eq_zero {z' : σ → MvPowerSeries σ K} (hc0 : ∀ j, constantCoeff (z' j) = 0) (ha : HasSubst z')
    (g : MvPowerSeries σ K) (hg : constantCoeff g = 0) : constantCoeff (substAlgHom (R := K) ha g) = 0 := by
  rw [eq_sum_X_mul_quotientByVar g hg, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, substAlgHom_X, map_mul, hc0, MulZeroClass.zero_mul]

lemma constantCoeff_subst {z' : σ → MvPowerSeries σ K} (hc0 : ∀ j, constantCoeff (z' j) = 0) (ha : HasSubst z')
    (g : MvPowerSeries σ K) : constantCoeff (substAlgHom (R := K) ha g) = constantCoeff g := by
  have hsplit : g = (g - C (constantCoeff g)) + algebraMap K _ (constantCoeff g) := by
    show g = (g - C (constantCoeff g)) + C (constantCoeff g); ring
  have h0 : constantCoeff (g - C (constantCoeff g)) = 0 := by simp
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, constantCoeff_subst_eq_zero hc0 ha _ h0, AlgHom.commutes, zero_add]
  show constantCoeff (C (constantCoeff g)) = _
  exact constantCoeff_C _

lemma map_subst_maximalIdeal_pow {z' : σ → MvPowerSeries σ K} (hz : IsFormalCoordinateSystem z') (ha : HasSubst z') (n : ℕ) :
    Ideal.map (substAlgHom (R := K) ha) (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) =
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  rw [Ideal.map_pow]
  congr 1
  conv_lhs => rw [maximalIdeal_eq_span_X]
  rw [Ideal.map_span, ← Set.range_comp]
  have : (⇑(substAlgHom (R := K) ha) ∘ (X : σ → MvPowerSeries σ K)) = z' := funext fun j => substAlgHom_X ha j
  rw [this]
  exact hz

theorem subst_surjective_of_isFormalCoordinateSystem {z' : σ → MvPowerSeries σ K} (hz : IsFormalCoordinateSystem z') (ha : HasSubst z') :
    Function.Surjective (substAlgHom (R := K) ha) := by
  set ψ := substAlgHom (R := K) ha with hψ
  set m := IsLocalRing.maximalIdeal (MvPowerSeries σ K) with hm
  have hmapmem : ∀ n h, h ∈ m ^ n → ψ h ∈ m ^ n := fun n h hh => by
    rw [← map_subst_maximalIdeal_pow hz ha n]; exact Ideal.mem_map_of_mem _ hh
  have step : ∀ n r, r ∈ m ^ n → ∃ h ∈ m ^ n, r - ψ h ∈ m ^ (n + 1) := by
    intro n r hr
    rw [← map_subst_maximalIdeal_pow hz ha n, Ideal.map] at hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      exact ⟨h, hh, by rw [sub_self]; exact zero_mem _⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, sub_self]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, h1m, h1r⟩ := hx
      obtain ⟨h2, h2m, h2r⟩ := hy
      refine ⟨h1 + h2, add_mem h1m h2m, ?_⟩
      have : x + y - ψ (h1 + h2) = (x - ψ h1) + (y - ψ h2) := by rw [map_add]; ring
      rw [this]; exact add_mem h1r h2r
    | smul c x _ hx =>
      obtain ⟨h, hhm, hhr⟩ := hx
      refine ⟨C (constantCoeff c) * h, Ideal.mul_mem_left _ _ hhm, ?_⟩
      have hxm : x ∈ m ^ n := by
        have : x = (x - ψ h) + ψ h := by ring
        rw [this]
        exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) hhr) (hmapmem n h hhm)
      have hCc : ψ (C (constantCoeff c)) = C (constantCoeff c) := ψ.commutes (constantCoeff c)
      have : c • x - ψ (C (constantCoeff c) * h) =
          C (constantCoeff c) * (x - ψ h) + (c - C (constantCoeff c)) * x := by
        rw [map_mul, hCc, smul_eq_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ hhr) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (mem_maximalIdeal_of_constantCoeff_eq_zero _ (by simp)) hxm
  intro f
  choose! H hHm hHr using step
  let g : ℕ → MvPowerSeries σ K := fun n => Nat.rec 0 (fun n gn => gn + H n (f - ψ gn)) n
  have hg : ∀ n, f - ψ (g n) ∈ m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      show f - ψ (g n + H n (f - ψ (g n))) ∈ _
      rw [map_add, sub_add_eq_sub_sub]
      exact hHr n _ ih
  have hd : ∀ n, g (n + 1) - g n ∈ m ^ n := fun n => by
    show (g n + H n (f - ψ (g n))) - g n ∈ _
    rw [add_sub_cancel_left]; exact hHm n _ (hg n)
  have hmono : ∀ n k, g (n + k) - g n ∈ m ^ n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have : g (n + (k + 1)) - g n = (g (n + k + 1) - g (n + k)) + (g (n + k) - g n) := by
        rw [← add_assoc]; ring
      rw [this]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd (n + k))) ih
  let G : MvPowerSeries σ K := fun d => coeff d (g (d.degree + 1))
  have hG : ∀ N, G - g N ∈ m ^ N := by
    intro N
    rw [hm, maximalIdeal_eq_span_X]
    apply mem_pow_span_X_of_coeff_eq_zero
    intro d hdN
    rw [map_sub, sub_eq_zero]
    show coeff d (g (d.degree + 1)) = coeff d (g N)
    have h1 := hmono (d.degree + 1) (N - (d.degree + 1))
    rw [show d.degree + 1 + (N - (d.degree + 1)) = N by omega] at h1
    exact (coeff_eq_of_sub_mem_maximalIdeal_pow _ _ _ h1 d (by omega)).symm
  refine ⟨G, ?_⟩
  have hmem : ∀ N, f - ψ G ∈ m ^ N := by
    intro N
    have : f - ψ G = (f - ψ (g N)) - ψ (G - g N) := by rw [map_sub]; ring
    rw [this]
    exact sub_mem (hg N) (hmapmem N _ (hG N))
  have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h2 : f - ψ G ∈ (⨅ i : ℕ, m ^ i) := Ideal.mem_iInf.mpr hmem
  rw [hinf, Ideal.mem_bot, sub_eq_zero] at h2
  exact h2.symm

end Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.PowerSeries

open PowerSeries

theorem coordSubstIsAutomorphism : CoordSubstIsAutomorphism.{u, v} := by
  intro K _ σ _ z' hz
  classical
  have hc0 := ((coordSystemIffJacobianInvertible K σ z').mp hz).1
  have ha : HasSubst z' := hasSubst_of_constantCoeff_zero hc0
  set ψ := substAlgHom (R := K) ha with hψ
  have hsurj := subst_surjective_of_isFormalCoordinateSystem hz ha
  choose w hw using fun i : σ => hsurj (X i)
  have hw0 : ∀ i, constantCoeff (w i) = 0 := fun i => by
    rw [← constantCoeff_subst hc0 ha, hw i, constantCoeff_X]
  have hwc : IsFormalCoordinateSystem w := by
    refine (coordSystemIffJacobianInvertible K σ w).mpr ⟨hw0, ?_⟩
    apply Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i j => constantCoeff (MvPowerSeries.pderiv (R := K) j (z' i)))
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hch := Foliation.CodimOne.PowerSeries.partialDerivChainRule K σ σ z' hc0 (w i) k
    rw [← substAlgHom_apply ha, ← hψ, hw i] at hch
    have hcs : ∀ g, constantCoeff (MvPowerSeries.subst z' g) = constantCoeff g := fun g => by
      rw [← substAlgHom_apply ha]; exact constantCoeff_subst hc0 ha g
    have := congrArg constantCoeff hch
    rw [constantCoeff_pderiv_X, map_sum] at this
    simp only [map_mul, hcs] at this
    simpa using this.symm
  have hwa : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  set χ := substAlgHom (R := K) hwa with hχ
  have hχsurj := subst_surjective_of_isFormalCoordinateSystem hwc hwa
  have hcomp : ψ.comp χ = AlgHom.id K _ := by
    apply Foliation.CodimOne.PowerSeries.algHom_ext_of_eq_on_X
    intro i
    rw [AlgHom.comp_apply, hχ, substAlgHom_X, hw i, AlgHom.id_apply]
  have hinj : Function.Injective ψ := by
    intro x y hxy
    obtain ⟨x', rfl⟩ := hχsurj x
    obtain ⟨y', rfl⟩ := hχsurj y
    have h1 : ψ (χ x') = x' := by rw [← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
    have h2 : ψ (χ y') = y' := by rw [← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
    rw [h1, h2] at hxy
    rw [hxy]
  have hbij : Function.Bijective ψ := ⟨hinj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective ψ hbij, fun f => ?_, fun j => ?_⟩
  · change ψ f = _
    rw [hψ, substAlgHom_apply]
  · change ψ (X j) = _
    rw [hψ, substAlgHom_X]

end Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.PowerSeries

def conjDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (e : A ≃ₐ[R] A) (D : Derivation R A A) :
    Derivation R A A where
  toFun a := e (D (e.symm a))
  map_add' a b := by simp
  map_smul' c a := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    show e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

@[simp] lemma conjDerivation_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (e : A ≃ₐ[R] A)
    (D : Derivation R A A) (a : A) : conjDerivation e D a = e (D (e.symm a)) := rfl

end Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.PowerSeries

open PowerSeries

theorem coordSystemDualDerivations : CoordSystemDualDerivations.{u, v} := by
  intro K _ σ _ _ z' hz
  obtain ⟨e, _, heX⟩ := coordSubstIsAutomorphism K σ z' hz
  have hsymm : ∀ j, e.symm (z' j) = X j := fun j => by rw [AlgEquiv.symm_apply_eq, heX]
  refine ⟨fun i => conjDerivation e (MvPowerSeries.pderiv (R := K) i), fun i j => ?_, fun D => ?_⟩
  · rw [conjDerivation_apply, hsymm]
    by_cases h : i = j
    · subst h; rw [pderiv_X_self, map_one, if_pos rfl]
    · rw [pderiv_X_of_ne (Ne.symm h), map_zero, if_neg h]
  · set E := D - ∑ j, D (z' j) • conjDerivation e (MvPowerSeries.pderiv (R := K) j) with hE
    have hEz : ∀ k, E (z' k) = 0 := by
      intro k
      rw [hE, Derivation.sub_apply, derivation_sum_apply, sub_eq_zero, Finset.sum_eq_single k]
      · rw [Derivation.smul_apply, conjDerivation_apply, hsymm, pderiv_X_self, map_one, smul_eq_mul, _root_.mul_one]
      · intro j _ hjk
        rw [Derivation.smul_apply, conjDerivation_apply, hsymm, pderiv_X_of_ne hjk.symm, map_zero, smul_zero]
      · simp
    have hE' : conjDerivation e.symm E = 0 := by
      apply derivation_eq_zero_of_X
      intro k
      rw [conjDerivation_apply, AlgEquiv.symm_symm, heX, hEz, map_zero]
    have hE0 : E = 0 := by
      ext a
      have := congrArg (fun F : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K) => e (F (e.symm a))) hE'
      simp only [conjDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, Derivation.zero_apply,
        map_zero] at this
      rw [this, Derivation.zero_apply]
    exact sub_eq_zero.mp hE0

end Foliation.CodimOne.PowerSeries
