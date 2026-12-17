import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.LimitLemma.AdicSubstitution

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

abbrev Oint : Type u := integralClosure (PowerSeries S.k) S.K'

theorem Oint_algebraMap_injective : Function.Injective (algebraMap (PowerSeries S.k) S.K') := by
  rw [IsScalarTower.algebraMap_eq (PowerSeries S.k) (LaurentSeries S.k) S.K']
  exact (algebraMap (LaurentSeries S.k) S.K').injective.comp
    (IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k))

theorem Oint_algebraMap_injective' :
    Function.Injective (algebraMap (PowerSeries S.k) S.Oint) := by
  intro a b h
  apply S.Oint_algebraMap_injective
  have := congrArg (fun x : S.Oint => (x : S.K')) h
  simpa using this

instance Oint_finite : Module.Finite (PowerSeries S.k) S.Oint :=
  IsIntegralClosure.finite (PowerSeries S.k) (LaurentSeries S.k) S.K' S.Oint

instance Oint_isDedekindDomain : IsDedekindDomain S.Oint :=
  integralClosure.isDedekindDomain (PowerSeries S.k) (LaurentSeries S.k) S.K'

instance Oint_isTorsionFree : Module.IsTorsionFree (PowerSeries S.k) S.Oint :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.1 h with h | h
    · left
      exact S.Oint_algebraMap_injective' (by rw [h, map_zero])
    · right
      exact h

instance Oint_free : Module.Free (PowerSeries S.k) S.Oint := inferInstance

def lamIdeal : Ideal S.Oint :=
  Ideal.span {algebraMap (PowerSeries S.k) S.Oint PowerSeries.X}

private theorem mem_pow_smul_top_iff' {R : Type*} [CommRing R] (I : Ideal R) {x : R} {j : ℕ} :
    x ∈ (I ^ j • ⊤ : Submodule R R) ↔ x ∈ I ^ j := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem mem_lamIdeal_pow_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι (PowerSeries S.k) S.Oint)
    (c : S.Oint) (j : ℕ) :
    c ∈ S.lamIdeal ^ j ↔
      ∀ i, b.equivFun c i ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)) ^ j := by
  simp only [lamIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨d, rfl⟩ i
    refine ⟨b.equivFun d i, ?_⟩
    rw [← map_pow, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
  · intro h
    choose d hd using h
    refine ⟨∑ i, d i • b i, ?_⟩
    conv_lhs => rw [← b.equivFun.symm_apply_apply c, Module.Basis.equivFun_symm_apply]
    rw [← map_pow, ← Algebra.smul_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd i, smul_smul]

instance lamIdeal_isAdicComplete : IsAdicComplete S.lamIdeal S.Oint := by
  classical
  let b := Module.Free.chooseBasis (PowerSeries S.k) S.Oint
  have hO : IsAdicComplete (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k))
      (PowerSeries S.k) := inferInstance
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have hc : ∀ i, b.equivFun x i = 0 := by
      intro i
      refine IsHausdorff.haus hO.toIsHausdorff _ fun j => ?_
      rw [SModEq.zero, mem_pow_smul_top_iff']
      have := hx j
      rw [SModEq.zero, mem_pow_smul_top_iff', S.mem_lamIdeal_pow_iff b] at this
      exact this i
    have : b.equivFun x = 0 := funext hc
    simpa using this
  · have hcoord : ∀ i, ∃ L : PowerSeries S.k, ∀ j, b.equivFun (f j) i ≡ L
        [SMOD ((Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)) ^ j • ⊤ :
          Submodule (PowerSeries S.k) (PowerSeries S.k))] := by
      intro i
      refine IsPrecomplete.prec hO.toIsPrecomplete fun {m m'} hmn => ?_
      have := hf hmn
      rw [SModEq.sub_mem, mem_pow_smul_top_iff', S.mem_lamIdeal_pow_iff b] at this
      rw [SModEq.sub_mem, mem_pow_smul_top_iff']
      simpa using this i
    choose L hL using hcoord
    refine ⟨∑ i, L i • b i, fun j => ?_⟩
    rw [SModEq.sub_mem, mem_pow_smul_top_iff', S.mem_lamIdeal_pow_iff b]
    intro i
    have := hL i j
    rw [SModEq.sub_mem, mem_pow_smul_top_iff'] at this
    rw [map_sub, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    exact this

theorem lamIdeal_le_jacobson : S.lamIdeal ≤ Ideal.jacobson ⊥ :=
  by simpa only [Ideal.jacobson_bot] using (HenselianRing.jac (I := S.lamIdeal))

theorem lamIdeal_eq_map :
    S.lamIdeal = Ideal.map (algebraMap (PowerSeries S.k) S.Oint)
      (Ideal.span {PowerSeries.X}) := by
  rw [lamIdeal, Ideal.map_span, Set.image_singleton]

instance spanX_isMaximal :
    (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)).IsMaximal := by
  rw [← PowerSeries.maximalIdeal_eq_span_X]
  exact IsLocalRing.maximalIdeal.isMaximal _

set_option synthInstance.maxHeartbeats 200000 in
theorem quotient_lamIdeal_isArtinianRing : IsArtinianRing (S.Oint ⧸ S.lamIdeal) := by
  rw [lamIdeal_eq_map]
  let _ := Ideal.Quotient.field (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k))
  let _ : Algebra (PowerSeries S.k ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)))
      (S.Oint ⧸ Ideal.map (algebraMap (PowerSeries S.k) S.Oint) (Ideal.span {PowerSeries.X})) :=
    Ideal.Quotient.algebraQuotientMapQuotient
  have _ : IsScalarTower (PowerSeries S.k)
      (PowerSeries S.k ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)))
      (S.Oint ⧸ Ideal.map (algebraMap (PowerSeries S.k) S.Oint) (Ideal.span {PowerSeries.X})) :=
    Ideal.Quotient.tower_quotient_map_quotient
  let _ : Module (PowerSeries S.k ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)))
      (S.Oint ⧸ Ideal.map (algebraMap (PowerSeries S.k) S.Oint) (Ideal.span {PowerSeries.X})) :=
    Algebra.toModule
  have : Module.Finite (PowerSeries S.k ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k)))
      (S.Oint ⧸ Ideal.map (algebraMap (PowerSeries S.k) S.Oint) (Ideal.span {PowerSeries.X})) :=
    Module.Finite.of_restrictScalars_finite (PowerSeries S.k) _ _
  exact IsArtinianRing.of_finite
    (PowerSeries S.k ⧸ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries S.k))) _

private theorem Oint_isUnit_of_mul_eq_one {M : Type*} [CommMonoid M] (a b : M) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

private theorem isUnit_of_isUnit_mk {a : S.Oint}
    (ha : IsUnit (Ideal.Quotient.mk S.lamIdeal a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk S.lamIdeal), Ideal.Quotient.eq] at hb
  have := Ideal.mem_jacobson_bot.1 (S.lamIdeal_le_jacobson hb) 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

instance Oint_isLocalRing : IsLocalRing S.Oint := by
  classical
  have hArt := S.quotient_lamIdeal_isArtinianRing
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  let mk := Ideal.Quotient.mk S.lamIdeal
  obtain ⟨N, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (mk a) (1 : S.Oint ⧸ S.lamIdeal)
  simp only [smul_eq_mul, mul_one] at hy
  set x := mk a with hx
  have hu : x ^ N * (x * y) = x ^ N := by
    calc x ^ N * (x * y) = x ^ N.succ * y := by rw [pow_succ]; ring
      _ = x ^ N := hy
  have hum : ∀ m, x ^ N * (x * y) ^ m = x ^ N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, hu]
  set e := (x * y) ^ N with he
  have hee : e * e = e := by
    have h1 : e * e = x ^ N * (x * y) ^ N * y ^ N := by rw [he, mul_pow]; ring
    rw [h1, hum, he, mul_pow]
  have hxe : x ^ N * e = x ^ N := hum N
  obtain ⟨e0, he0⟩ := Ideal.Quotient.mk_surjective e
  let f : Polynomial S.Oint := Polynomial.X ^ 2 - Polynomial.X
  have hf : f.Monic := by
    refine (Polynomial.monic_X_pow 2).sub_of_left ?_
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    norm_num
  have h1 : f.eval e0 ∈ S.lamIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, map_sub, map_pow]
    change mk e0 ^ 2 - mk e0 = 0
    rw [he0, sq, hee, sub_self]
  have h2 : IsUnit (Ideal.Quotient.mk S.lamIdeal (f.derivative.eval e0)) := by
    have : f.derivative.eval e0 = 2 * e0 - 1 := by
      simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    rw [this]
    refine Oint_isUnit_of_mul_eq_one _ (Ideal.Quotient.mk S.lamIdeal (2 * e0 - 1)) ?_
    rw [← map_mul]
    change mk ((2 * e0 - 1) * (2 * e0 - 1)) = 1
    have : (2 * e0 - 1) * (2 * e0 - 1) = 4 * (e0 * e0) - 4 * e0 + 1 := by ring
    rw [this, map_add, map_sub, map_mul, map_mul, map_mul, he0, hee, map_one]
    ring
  obtain ⟨ê, hroot, hdiff⟩ := HenselianRing.is_henselian f hf e0 h1 h2
  have hmk : mk ê = e := by
    rw [← he0]
    exact Ideal.Quotient.eq.2 hdiff
  have hê : ê * (ê - 1) = 0 := by
    have := hroot.eq_zero
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at this
    rw [← this]
    ring
  rcases mul_eq_zero.1 hê with h0 | h0
  · right
    have he0' : e = 0 := by rw [← hmk, h0, map_zero]
    have hxN : x ^ N = 0 := by rw [← hxe, he0', mul_zero]
    have haN : a ^ N ∈ S.lamIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact hxN
    have hunit : IsUnit (1 - a ^ N) := by
      have := Ideal.mem_jacobson_bot.1 (S.lamIdeal_le_jacobson haN) (-1)
      rwa [mul_neg_one, neg_add_eq_sub] at this
    have hgeom : (∑ i ∈ Finset.range N, a ^ i) * (1 - a) = 1 - a ^ N := by
      rw [← neg_sub, mul_neg, geom_sum_mul, neg_sub]
    rw [← hgeom] at hunit
    exact isUnit_of_mul_isUnit_right hunit
  · left
    have he1 : e = 1 := by rw [← hmk, sub_eq_zero.1 h0, map_one]
    apply S.isUnit_of_isUnit_mk
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp only [pow_zero, pow_one] at hy
      exact Oint_isUnit_of_mul_eq_one _ _ hy
    · refine Oint_isUnit_of_mul_eq_one x (x ^ (N - 1) * y ^ N) ?_
      rw [← he1, he, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN]

theorem lamIdeal_le_maximalIdeal : S.lamIdeal ≤ IsLocalRing.maximalIdeal S.Oint := by
  rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact S.lamIdeal_le_jacobson

theorem lam_mem_maximalIdeal :
    algebraMap (PowerSeries S.k) S.Oint PowerSeries.X ∈ IsLocalRing.maximalIdeal S.Oint :=
  S.lamIdeal_le_maximalIdeal (Ideal.subset_span rfl)

theorem lam_ne_zero : algebraMap (PowerSeries S.k) S.Oint PowerSeries.X ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (PowerSeries S.k) S.Oint)]
  exact fun h => PowerSeries.X_ne_zero (S.Oint_algebraMap_injective' h)

theorem Oint_not_isField : ¬ IsField S.Oint := by
  intro h
  have hu : IsUnit (algebraMap (PowerSeries S.k) S.Oint PowerSeries.X) := by
    obtain ⟨v, hv⟩ := h.mul_inv_cancel S.lam_ne_zero
    exact Oint_isUnit_of_mul_eq_one _ v hv
  exact (IsLocalRing.mem_maximalIdeal _).1 S.lam_mem_maximalIdeal hu

instance Oint_isDiscreteValuationRing : IsDiscreteValuationRing S.Oint :=
  ((IsDiscreteValuationRing.TFAE (R := S.Oint) S.Oint_not_isField).out 1 3).2
    S.Oint_isDedekindDomain

def xiO (i : Fin n) : S.Oint :=
  ⟨S.xi i, S.xi_isIntegral i⟩

theorem xiO_mem_maximalIdeal (i : Fin n) : S.xiO i ∈ IsLocalRing.maximalIdeal S.Oint := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  apply S.xi_nonunit i v v.2
  have := congrArg (fun z : S.Oint => (z : S.K')) hv
  simpa [xiO] using this

theorem exists_maximalIdeal_pow_le_lamIdeal :
    ∃ N : ℕ, IsLocalRing.maximalIdeal S.Oint ^ N ≤ S.lamIdeal := by
  have := S.quotient_lamIdeal_isArtinianRing
  exact IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient S.lamIdeal

theorem exists_pow_mem_lamIdeal {z : S.Oint} (hz : z ∈ IsLocalRing.maximalIdeal S.Oint) :
    ∃ N : ℕ, z ^ N ∈ S.lamIdeal := by
  obtain ⟨N, hN⟩ := S.exists_maximalIdeal_pow_le_lamIdeal
  exact ⟨N, hN (Ideal.pow_mem_pow hz N)⟩

theorem xiO_pow_mem (i : Fin n) : ∃ N : ℕ, S.xiO i ^ N ∈ S.lamIdeal :=
  S.exists_pow_mem_lamIdeal (S.xiO_mem_maximalIdeal i)

end Setting

end LimitLemma

end LargeCharacteristic

end
