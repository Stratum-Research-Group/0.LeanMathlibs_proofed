import LargeCharacteristic.LimitLemma.SepBaseChange

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace SepBaseChange

section Coefficients

variable {k k₁ : Type*} [Field k] [Field k₁]

theorem coeff_ofPowerSeries_neg (x : PowerSeries k₁) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ k₁ x).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨t, ht⟩
  have : (0 : ℤ) ≤ m := by
    rw [← ht]
    exact Int.natCast_nonneg _
  omega

def linPS (ℓ : k₁ →+ k) (x : PowerSeries k₁) : PowerSeries k :=
  PowerSeries.mk fun m => ℓ (PowerSeries.coeff m x)

def linLS (ℓ : k₁ →+ k) (x : LaurentSeries k₁) : LaurentSeries k :=
  HahnSeries.map x ℓ

theorem coeff_linLS (ℓ : k₁ →+ k) (x : LaurentSeries k₁) (m : ℤ) :
    (linLS ℓ x).coeff m = ℓ (x.coeff m) := rfl

theorem linLS_add (ℓ : k₁ →+ k) (x y : LaurentSeries k₁) :
    linLS ℓ (x + y) = linLS ℓ x + linLS ℓ y := by
  ext m
  simp [coeff_linLS]

theorem linLS_zero (ℓ : k₁ →+ k) : linLS ℓ (0 : LaurentSeries k₁) = 0 := by
  ext m
  simp [coeff_linLS]

theorem coeff_ofPowerSeries_linPS (ℓ : k₁ →+ k) (x : PowerSeries k₁) (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ k (linPS ℓ x)).coeff m =
      ℓ ((HahnSeries.ofPowerSeries ℤ k₁ x).coeff m) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [coeff_ofPowerSeries_neg _ hm, coeff_ofPowerSeries_neg _ hm, map_zero]
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff, linPS,
      PowerSeries.coeff_mk]

theorem linLS_ofPowerSeries (ℓ : k₁ →+ k) (x : PowerSeries k₁) :
    linLS ℓ (HahnSeries.ofPowerSeries ℤ k₁ x) = HahnSeries.ofPowerSeries ℤ k (linPS ℓ x) := by
  ext m
  rw [coeff_linLS, coeff_ofPowerSeries_linPS]

theorem linLS_single_mul (ℓ : k₁ →+ k) (m : ℤ) (x : PowerSeries k₁) :
    linLS ℓ (HahnSeries.single m (1 : k₁) * HahnSeries.ofPowerSeries ℤ k₁ x) =
      HahnSeries.single m (1 : k) * HahnSeries.ofPowerSeries ℤ k (linPS ℓ x) := by
  ext t
  have e : t = (t - m) + m := by ring
  rw [coeff_linLS, e, HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_mul_add, one_mul,
    one_mul, coeff_ofPowerSeries_linPS]

theorem linPS_map_mul {j : k →+* k₁} (ℓ : k₁ →+ k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (P : PowerSeries k) (Q : PowerSeries k₁) :
    linPS ℓ (PowerSeries.map j P * Q) = P * linPS ℓ Q := by
  ext m
  rw [linPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [PowerSeries.coeff_map, hℓ, linPS, PowerSeries.coeff_mk]

end Coefficients

section Lambda

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)

theorem laurentMap_single (m : ℤ) :
    laurentMap S j (HahnSeries.single m 1) = HahnSeries.single m 1 := by
  let _ : Algebra (LaurentSeries S.k) (LaurentSeries k₁) := (laurentMap S j).toAlgebra
  exact LaurentDescent.algebraMap_single (laurentMap_ofPowerSeries S j) m

theorem linLS_laurentMap_mul (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (c : LaurentSeries S.k) (x : LaurentSeries k₁) :
    linLS ℓ (laurentMap S j c * x) = c * linLS ℓ x := by
  have key : ∀ (a b : ℤ) (P : PowerSeries S.k) (Q : PowerSeries k₁),
      linLS ℓ (laurentMap S j (HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ S.k P) *
        (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ k₁ Q)) =
      (HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ S.k P) *
        linLS ℓ (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ k₁ Q) := by
    intro a b P Q
    rw [map_mul, laurentMap_single, laurentMap_ofPowerSeries, linLS_single_mul]
    have e1 : HahnSeries.single a (1 : k₁) *
        HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j P) *
          (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ k₁ Q) =
        HahnSeries.single (a + b) 1 * HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j P * Q) := by
      rw [map_mul, show (HahnSeries.single (a + b) (1 : k₁) : LaurentSeries k₁) =
        HahnSeries.single a 1 * HahnSeries.single b 1 by rw [HahnSeries.single_mul_single, mul_one]]
      ring
    have e2 : HahnSeries.single a (1 : S.k) * HahnSeries.ofPowerSeries ℤ S.k P *
        (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ S.k (linPS ℓ Q)) =
        HahnSeries.single (a + b) 1 * HahnSeries.ofPowerSeries ℤ S.k (P * linPS ℓ Q) := by
      rw [map_mul, show (HahnSeries.single (a + b) (1 : S.k) : LaurentSeries S.k) =
        HahnSeries.single a 1 * HahnSeries.single b 1 by rw [HahnSeries.single_mul_single, mul_one]]
      ring
    rw [e1, e2, linLS_single_mul, linPS_map_mul ℓ hℓ]
  have h := key c.order x.order c.powerSeriesPart x.powerSeriesPart
  rwa [LaurentSeries.single_order_mul_powerSeriesPart,
    LaurentSeries.single_order_mul_powerSeriesPart] at h

theorem equivK_root : equivK S (AdjoinRoot.root _) = prim S := by
  simp [equivK, IntermediateField.adjoinRootEquivAdjoin_apply_root]

theorem iota_prim : iota S j (prim S) = AdjoinRoot.root (minp₁ S j) := by
  rw [← equivK_root S]
  simp only [iota, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply]
  exact AdjoinRoot.lift_root _

theorem iota_smul (a : LaurentSeries S.k) (u : S.K') :
    iota S j (a • u) = laurentMap S j a • iota S j u := by
  rw [Algebra.smul_def, map_mul, iota_algebraMap_laurent, Algebra.smul_def]

variable [Fact (Irreducible (minp₁ S j))]

def pb₁ : PowerBasis (LaurentSeries k₁) (AdjoinRoot (minp₁ S j)) :=
  AdjoinRoot.powerBasis (Fact.out : Irreducible (minp₁ S j)).ne_zero

theorem pb₁_basis (i : Fin (pb₁ S j).dim) :
    (pb₁ S j).basis i = AdjoinRoot.root (minp₁ S j) ^ (i : ℕ) := by
  rw [PowerBasis.coe_basis]
  rfl

theorem pb₁_dim : (pb₁ S j).dim = (minpoly (LaurentSeries S.k) (prim S)).natDegree := by
  show (minp₁ S j).natDegree = _
  rw [minp₁, Polynomial.natDegree_map]

def lamHom (ℓ : k₁ →+ S.k) : AdjoinRoot (minp₁ S j) →+ S.K' where
  toFun w := ∑ i : Fin (pb₁ S j).dim, linLS ℓ ((pb₁ S j).basis.repr w i) • prim S ^ (i : ℕ)
  map_zero' := by simp [linLS_zero]
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, Finsupp.add_apply, linLS_add, add_smul]

theorem lamHom_apply (ℓ : k₁ →+ S.k) (w : AdjoinRoot (minp₁ S j)) :
    lamHom S j ℓ w =
      ∑ i : Fin (pb₁ S j).dim, linLS ℓ ((pb₁ S j).basis.repr w i) • prim S ^ (i : ℕ) := rfl

theorem lamHom_smul_basis (ℓ : k₁ →+ S.k) (c : LaurentSeries k₁) (i : Fin (pb₁ S j).dim) :
    lamHom S j ℓ (c • (pb₁ S j).basis i) = linLS ℓ c • prim S ^ (i : ℕ) := by
  classical
  rw [lamHom_apply, map_smul, (pb₁ S j).basis.repr_self i, Finset.sum_eq_single i]
  · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hb, smul_zero, linLS_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem lamHom_smul_iota (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (u : S.K') (c : LaurentSeries k₁) :
    lamHom S j ℓ (c • iota S j u) = linLS ℓ c • u := by
  have hne := minpoly.ne_zero (isIntegral_prim S)
  set pbK := (AdjoinRoot.powerBasis hne).map (equivK S) with hpbK
  have hspan : u ∈ Submodule.span (LaurentSeries S.k) (Set.range pbK.basis) := by
    rw [pbK.basis.span_eq]
    exact Submodule.mem_top
  induction hspan using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hgen : pbK.gen = prim S := by
      rw [hpbK, PowerBasis.map_gen]
      exact equivK_root S
    have hi : (i : ℕ) < (pb₁ S j).dim := by
      rw [pb₁_dim]
      exact i.2
    rw [PowerBasis.coe_basis, hgen, map_pow, iota_prim]
    have e : AdjoinRoot.root (minp₁ S j) ^ (i : ℕ) = (pb₁ S j).basis ⟨i, hi⟩ := by
      rw [pb₁_basis]
    rw [e, lamHom_smul_basis]
  | zero =>
    rw [map_zero, smul_zero, map_zero, smul_zero]
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, map_add, hx, hy, smul_add]
  | smul a x _ hx =>
    rw [iota_smul, smul_smul, hx, mul_comm, linLS_laurentMap_mul S j ℓ hℓ, mul_smul]
    exact smul_comm _ _ _

theorem lamHom_mul_iota (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (w : AdjoinRoot (minp₁ S j)) (u : S.K') :
    lamHom S j ℓ (w * iota S j u) = lamHom S j ℓ w * u := by
  conv_lhs => rw [← (pb₁ S j).basis.sum_repr w]
  rw [Finset.sum_mul, map_sum, lamHom_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, pb₁_basis, ← iota_prim, ← map_pow, ← map_mul, lamHom_smul_iota S j ℓ hℓ,
    smul_mul_assoc]

theorem lamHom_algebraMap (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (c : PowerSeries k₁) :
    lamHom S j ℓ (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) c) =
      algebraMap (PowerSeries S.k) S.K' (linPS ℓ c) := by
  have e : algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) c =
      (HahnSeries.ofPowerSeries ℤ k₁ c) • iota S j 1 := by
    rw [map_one, Algebra.smul_def, mul_one,
      IsScalarTower.algebraMap_apply (PowerSeries k₁) (LaurentSeries k₁)]
    rfl
  rw [e, lamHom_smul_iota S j ℓ hℓ, linLS_ofPowerSeries, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply (PowerSeries S.k) (LaurentSeries S.k) S.K']
  rfl

end Lambda

section LambdaIntegral

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)
variable [Fact (Irreducible (minp₁ S j))]

theorem isIntegral_root :
    IsIntegral (PowerSeries k₁) (AdjoinRoot.root (minp₁ S j)) := by
  have hprimO := isIntegral_prim_powerSeries S
  set Q₀ := minpoly (PowerSeries S.k) (prim S) with hQ₀
  have hK : minpoly (LaurentSeries S.k) (prim S) =
      Q₀.map (algebraMap (PowerSeries S.k) (LaurentSeries S.k)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (LaurentSeries S.k) hprimO
  have hcomp : (laurentMap S j).comp (algebraMap (PowerSeries S.k) (LaurentSeries S.k)) =
      (algebraMap (PowerSeries k₁) (LaurentSeries k₁)).comp (PowerSeries.map j) :=
    RingHom.ext (laurentMap_algebraMap S j)
  have hf : minp₁ S j =
      (Q₀.map (PowerSeries.map j)).map (algebraMap (PowerSeries k₁) (LaurentSeries k₁)) := by
    rw [minp₁, hK, Polynomial.map_map, Polynomial.map_map, hcomp]
  refine ⟨Q₀.map (PowerSeries.map j), (minpoly.monic hprimO).map _, ?_⟩
  rw [IsScalarTower.algebraMap_eq (PowerSeries k₁) (LaurentSeries k₁) (AdjoinRoot (minp₁ S j)),
    AdjoinRoot.algebraMap_eq, ← Polynomial.eval₂_map, ← hf]
  exact AdjoinRoot.eval₂_root _

theorem isIntegral_lamHom_aeval (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (P : Polynomial (PowerSeries k₁)) :
    IsIntegral (PowerSeries S.k)
      (lamHom S j ℓ (Polynomial.aeval (AdjoinRoot.root (minp₁ S j)) P)) := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [Algebra.smul_def, ← iota_prim, ← map_pow, lamHom_mul_iota S j ℓ hℓ,
    lamHom_algebraMap S j ℓ hℓ]
  exact isIntegral_algebraMap.mul ((isIntegral_prim_powerSeries S).pow _)

theorem exists_isIntegral_lamHom (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x) :
    ∃ c₀ : ℕ, ∀ w : AdjoinRoot (minp₁ S j), IsIntegral (PowerSeries k₁) w →
      IsIntegral (PowerSeries S.k) (lamHom S j ℓ
        (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.X ^ c₀) * w)) := by
  have := isSeparable_adjoinRoot S j
  set B := pb₁ S j with hB
  have hgen : B.gen = AdjoinRoot.root (minp₁ S j) := rfl
  have hint : IsIntegral (PowerSeries k₁) B.gen := hgen ▸ isIntegral_root S j
  have hδint : IsIntegral (PowerSeries k₁) (Algebra.discr (LaurentSeries k₁) B.basis) :=
    Algebra.discr_isIntegral (LaurentSeries k₁) fun i => by
      rw [PowerBasis.coe_basis]
      exact hint.pow _
  obtain ⟨δ₀, hδ₀⟩ := IsIntegrallyClosed.isIntegral_iff.1 hδint
  have hδne : Algebra.discr (LaurentSeries k₁) B.basis ≠ 0 :=
    Algebra.discr_not_zero_of_basis _ B.basis
  have hδ₀ne : δ₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hδ₀
    exact hδne hδ₀.symm
  have hu : IsUnit (PowerSeries.divXPowOrder δ₀) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact fun h => hδ₀ne (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h)
  obtain ⟨u, hu'⟩ := hu
  refine ⟨δ₀.order.toNat, fun w hw => ?_⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (LaurentSeries k₁) (R := PowerSeries k₁) hint hw
  rw [← hδ₀, Algebra.smul_def, ← IsScalarTower.algebraMap_apply] at hmem
  have hX : algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.X ^ δ₀.order.toNat)
      * w = algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (↑u⁻¹ : PowerSeries k₁) *
        (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) δ₀ * w) := by
    conv_rhs => rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := δ₀), ← hu']
    rw [← mul_assoc, ← map_mul, mul_comm (↑u⁻¹ : PowerSeries k₁), mul_assoc, Units.mul_inv,
      mul_one]
  have hmem' : algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.X ^ δ₀.order.toNat)
      * w ∈ Algebra.adjoin (PowerSeries k₁) {B.gen} := by
    rw [hX]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hmem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem'
  obtain ⟨P, hP⟩ := hmem'
  rw [← hP]
  exact isIntegral_lamHom_aeval S j ℓ hℓ P

end LambdaIntegral

section Compare

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)
variable [Fact (Irreducible (minp₁ S j))]

theorem lamHom_algebraMap_mul (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (a : PowerSeries S.k) (w : AdjoinRoot (minp₁ S j)) :
    lamHom S j ℓ (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.map j a) * w) =
      algebraMap (PowerSeries S.k) S.K' a * lamHom S j ℓ w := by
  have e : algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.map j a) * w =
      laurentMap S j (algebraMap (PowerSeries S.k) (LaurentSeries S.k) a) • w := by
    rw [laurentMap_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  rw [e, lamHom_apply, lamHom_apply, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, linLS_laurentMap_mul S j ℓ hℓ, mul_smul,
    Algebra.smul_def (algebraMap (PowerSeries S.k) (LaurentSeries S.k) a),
    ← IsScalarTower.algebraMap_apply]

def linLam (ℓ : k₁ →+ S.k) (G : MvPowerSeries (Fin n) (PowerSeries k₁)) :
    MvPowerSeries (Fin n) (PowerSeries S.k) :=
  fun e => linPS ℓ (coeff e G)

theorem coeff_linLam (ℓ : k₁ →+ S.k) (G : MvPowerSeries (Fin n) (PowerSeries k₁))
    (e : Fin n →₀ ℕ) : coeff e (linLam S ℓ G) = linPS ℓ (coeff e G) := rfl

theorem linPS_add (ℓ : k₁ →+ S.k) (x y : PowerSeries k₁) :
    linPS ℓ (x + y) = linPS ℓ x + linPS ℓ y := by
  ext m
  simp [linPS]

theorem linPS_zero (ℓ : k₁ →+ S.k) : linPS ℓ (0 : PowerSeries k₁) = 0 := by
  ext m
  simp [linPS]

theorem linLam_add (ℓ : k₁ →+ S.k) (G H : MvPowerSeries (Fin n) (PowerSeries k₁)) :
    linLam S ℓ (G + H) = linLam S ℓ G + linLam S ℓ H := by
  ext e
  rw [coeff_linLam, map_add, map_add, coeff_linLam, coeff_linLam, linPS_add]

def lamTilde (ℓ : k₁ →+ S.k) (z : MvPowerSeries (Fin n) (AdjoinRoot (minp₁ S j))) :
    MvPowerSeries (Fin n) S.K' :=
  fun e => lamHom S j ℓ (coeff e z)

theorem coeff_lamTilde (ℓ : k₁ →+ S.k) (z : MvPowerSeries (Fin n) (AdjoinRoot (minp₁ S j)))
    (e : Fin n →₀ ℕ) : coeff e (lamTilde S j ℓ z) = lamHom S j ℓ (coeff e z) := rfl

theorem lamTilde_add (ℓ : k₁ →+ S.k) (z w : MvPowerSeries (Fin n) (AdjoinRoot (minp₁ S j))) :
    lamTilde S j ℓ (z + w) = lamTilde S j ℓ z + lamTilde S j ℓ w := by
  ext e
  rw [coeff_lamTilde, map_add, map_add, map_add, coeff_lamTilde, coeff_lamTilde]

theorem lamTilde_mul_map (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (z : MvPowerSeries (Fin n) (AdjoinRoot (minp₁ S j))) (Q : MvPowerSeries (Fin n) S.K') :
    lamTilde S j ℓ (z * MvPowerSeries.map (iota S j) Q) = lamTilde S j ℓ z * Q := by
  ext e
  rw [coeff_lamTilde, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_map, lamHom_mul_iota S j ℓ hℓ, coeff_lamTilde]

end Compare

section Main

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)
variable [Fact (Irreducible (minp₁ S j))] [Fact p.Prime] [CharP k₁ p] [IsSepClosed k₁]

def io₁ (hj : IsPSeparable p j) :
    MvPowerSeries (Fin n) (PowerSeries k₁) →+* MvPowerSeries (Fin n) (AdjoinRoot (minp₁ S j)) :=
  (newSetting S j hj).io

theorem io₁_C (hj : IsPSeparable p j) (c : PowerSeries k₁) :
    io₁ S j hj (C c) = C (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) c) :=
  (newSetting S j hj).io_isExpansion.apply_C c

theorem io₁_X (hj : IsPSeparable p j) (i : Fin n) :
    io₁ S j hj (X i) = C (iota S j (S.xi i)) + X i :=
  (newSetting S j hj).io_isExpansion.apply_X i

theorem io₁_map (hj : IsPSeparable p j) (g : S.Lam) :
    io₁ S j hj (MvPowerSeries.map (PowerSeries.map j) g) = MvPowerSeries.map (iota S j) (S.io g) :=
  io_newSetting S j hj g

theorem isIntegral_coeff_io₁ (hj : IsPSeparable p j) (g : MvPowerSeries (Fin n) (PowerSeries k₁))
    (e : Fin n →₀ ℕ) : IsIntegral (PowerSeries k₁) (coeff e (io₁ S j hj g)) :=
  (newSetting S j hj).io_isExpansion.isIntegral_coeff g e

theorem monomial_eq_C_mul {R : Type*} [CommSemiring R] (b : Fin n →₀ ℕ) (c : R) :
    (monomial b c : MvPowerSeries (Fin n) R) = C c * monomial b 1 := by
  ext e
  rw [coeff_C_mul, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem io_linLam_monomial (hj : IsPSeparable p j) (ℓ : k₁ →+ S.k)
    (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x) (b : Fin n →₀ ℕ) (c : PowerSeries k₁) :
    S.io (linLam S ℓ (monomial b c)) = lamTilde S j ℓ (io₁ S j hj (monomial b c)) := by
  classical
  have hexp0 := S.io_isExpansion
  have hlin : linLam S ℓ (monomial b c) = C (linPS ℓ c) * monomial b 1 := by
    refine MvPowerSeries.ext fun e => ?_
    rw [coeff_linLam, ← monomial_eq_C_mul, coeff_monomial, coeff_monomial]
    split_ifs
    · rfl
    · exact linPS_zero S ℓ
  have hmap : MvPowerSeries.map (PowerSeries.map j) (monomial b (1 : PowerSeries S.k)) =
      monomial b 1 := by
    rw [MvPowerSeries.map_monomial, map_one]
  have h2 : io₁ S j hj (monomial b 1) = MvPowerSeries.map (iota S j) (S.io (monomial b 1)) := by
    rw [← io₁_map S j hj, hmap]
  rw [hlin, monomial_eq_C_mul b c, map_mul, map_mul, hexp0.apply_C, io₁_C, h2,
    lamTilde_mul_map S j ℓ hℓ]
  congr 1
  ext e
  rw [coeff_lamTilde, coeff_C, coeff_C]
  split_ifs
  · exact (lamHom_algebraMap S j ℓ hℓ c).symm
  · exact (map_zero _).symm

theorem io_linLam_coe (hj : IsPSeparable p j) (ℓ : k₁ →+ S.k)
    (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x) (P : MvPolynomial (Fin n) (PowerSeries k₁)) :
    S.io (linLam S ℓ (P : MvPowerSeries (Fin n) (PowerSeries k₁))) =
      lamTilde S j ℓ (io₁ S j hj (P : MvPowerSeries (Fin n) (PowerSeries k₁))) := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [MvPolynomial.coe_monomial]
    exact io_linLam_monomial S j hj ℓ hℓ b c
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, linLam_add, map_add, hP, hQ, map_add, lamTilde_add]

end Main

section Krull

theorem zetaIdeal_le_maximalIdeal {m : ℕ} {O L : Type*} [CommRing O] [CommRing L] [Algebra O L]
    [IsLocalRing (integralClosure O L)] (ζ : Fin m → L) (hζ : ∀ i, IsIntegral O (ζ i))
    (hnu : ∀ i y, IsIntegral O y → ζ i * y ≠ 1) :
    ExpansionContinuity.zetaIdeal ζ hζ ≤ IsLocalRing.maximalIdeal (integralClosure O L) := by
  rw [ExpansionContinuity.zetaIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact hnu i v.1 v.2 (congrArg Subtype.val hv)

theorem not_isUnit_lambda {k L : Type*} [Field k] [Field L] [Algebra (PowerSeries k) L]
    [Algebra (LaurentSeries k) L] [IsScalarTower (PowerSeries k) (LaurentSeries k) L] :
    ¬ IsUnit (⟨algebraMap (PowerSeries k) L PowerSeries.X, isIntegral_algebraMap⟩ :
      integralClosure (PowerSeries k) L) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : algebraMap (PowerSeries k) L PowerSeries.X * v.1 = 1 := congrArg Subtype.val hv
  set x := algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X with hx
  have hx0 : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 PowerSeries.X_ne_zero
  rw [IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) L] at hv'
  have hvx : v.1 = algebraMap (LaurentSeries k) L x⁻¹ := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right hv'
  have hint : IsIntegral (PowerSeries k) x⁻¹ := by
    have h1 := v.2
    rw [hvx] at h1
    exact (isIntegral_algebraMap_iff).1 h1
  obtain ⟨o, ho⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h2 : algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X * o) = 1 := by
    rw [map_mul, ho, ← hx, mul_inv_cancel₀ hx0]
  have h3 : PowerSeries.X * o = 1 := IsFractionRing.injective _ (LaurentSeries k) (by rw [h2, map_one])
  have h4 := congrArg (PowerSeries.constantCoeff (R := k)) h3
  simp at h4

theorem lambda_ne_zero {k L : Type*} [Field k] [Field L] [Algebra (PowerSeries k) L]
    [Algebra (LaurentSeries k) L] [IsScalarTower (PowerSeries k) (LaurentSeries k) L] :
    (⟨algebraMap (PowerSeries k) L PowerSeries.X, isIntegral_algebraMap⟩ :
      integralClosure (PowerSeries k) L) ≠ 0 := by
  intro h
  have h1 := congrArg Subtype.val h
  simp only [ZeroMemClass.coe_zero] at h1
  rw [IsScalarTower.algebraMap_apply (PowerSeries k) (LaurentSeries k) L, _root_.map_eq_zero,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
  exact PowerSeries.X_ne_zero h1

end Krull

section Compare2

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)
variable [Fact (Irreducible (minp₁ S j))] [Fact p.Prime] [CharP k₁ p] [IsSepClosed k₁]

theorem io_linLam (hj : IsPSeparable p j) (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x)
    (G : MvPowerSeries (Fin n) (PowerSeries k₁)) :
    S.io (linLam S ℓ G) = lamTilde S j ℓ (io₁ S j hj G) := by
  classical
  have hdvr : IsDiscreteValuationRing (integralClosure (PowerSeries S.k) S.K') :=
    S.integralClosure_isDiscreteValuationRing.1
  have hdvr₁ : IsDiscreteValuationRing
      (integralClosure (PowerSeries k₁) (AdjoinRoot (minp₁ S j))) :=
    (newSetting S j hj).integralClosure_isDiscreteValuationRing.1
  have hexp := S.io_isExpansion
  have hζ : ∀ i, IsIntegral (PowerSeries S.k) (S.xi i) := S.xi_isIntegral
  have hζ₁ : ∀ i, IsIntegral (PowerSeries k₁) (iota S j (S.xi i)) := fun i =>
    isIntegral_iota S j (hζ i)
  have h𝔞 := zetaIdeal_le_maximalIdeal S.xi hζ S.xi_nonunit
  have h𝔞₁ := zetaIdeal_le_maximalIdeal (fun i => iota S j (S.xi i)) hζ₁ (xi_nonunit S j hj)
  obtain ⟨κ, hκ⟩ := CoefficientDescent.exists_pow_le_span_pow _ h𝔞 lambda_ne_zero
  obtain ⟨κ₁, hκ₁⟩ := CoefficientDescent.exists_pow_le_span_pow _ h𝔞₁ lambda_ne_zero
  obtain ⟨c₀, hc₀⟩ := exists_isIntegral_lamHom S j ℓ hℓ
  refine MvPowerSeries.ext fun e => ?_
  set D := coeff e (S.io (linLam S ℓ G)) - coeff e (lamTilde S j ℓ (io₁ S j hj G)) with hD
  have key : ∀ M : ℕ, ∃ z : S.K', IsIntegral (PowerSeries S.k) z ∧
      D = algebraMap (PowerSeries S.k) S.K' (PowerSeries.X ^ M) * z := by
    intro M
    set N := e.degree + κ₁ * (c₀ + M) + κ * M with hN
    set P : MvPowerSeries (Fin n) (PowerSeries k₁) :=
      ((truncTotal N G : MvPolynomial (Fin n) (PowerSeries k₁)) :
        MvPowerSeries (Fin n) (PowerSeries k₁)) with hPdef
    have hr : ExpansionContinuity.LowOrder N (G - P) := by
      intro b hb
      rw [map_sub, hPdef, MvPolynomial.coeff_coe, coeff_truncTotal _ hb, sub_self]
    have hr0 : ExpansionContinuity.LowOrder N (linLam S ℓ (G - P)) := by
      intro b hb
      rw [coeff_linLam, hr b hb, linPS_zero]
    have hsplitD : D = coeff e (S.io (linLam S ℓ (G - P))) -
        lamHom S j ℓ (coeff e (io₁ S j hj (G - P))) := by
      have h1 := io_linLam_coe S j hj ℓ hℓ (truncTotal N G)
      have hG : G = P + (G - P) := by ring
      rw [← hPdef] at h1
      rw [hD]
      conv_lhs => rw [hG]
      simp only [linLam_add, map_add, lamTilde_add]
      rw [h1, coeff_lamTilde S j ℓ (io₁ S j hj (G - P))]
      ring
    have ha := ExpansionContinuity.coeff_mem_zetaIdeal_pow S.io S.xi hexp.apply_X
      hexp.isIntegral_coeff hζ N _ hr0 e
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
      (hκ M (Ideal.pow_le_pow_right (by omega) ha))
    have hb := ExpansionContinuity.coeff_mem_zetaIdeal_pow (io₁ S j hj)
      (fun i => iota S j (S.xi i)) (io₁_X S j hj) (isIntegral_coeff_io₁ S j hj) hζ₁ N _ hr e
    obtain ⟨y₁, hy₁⟩ := Ideal.mem_span_singleton'.1
      (hκ₁ (c₀ + M) (Ideal.pow_le_pow_right (by omega) hb))
    have hy₁' : coeff e (io₁ S j hj (G - P)) =
        algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j))
          (PowerSeries.map j (PowerSeries.X ^ M)) *
        (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j)) (PowerSeries.X ^ c₀) * y₁.1) := by
      have h1 := congrArg Subtype.val hy₁
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h1
      rw [← h1, map_pow, PowerSeries.map_X, map_pow, map_pow, pow_add]
      ring
    refine ⟨y.1 - lamHom S j ℓ (algebraMap (PowerSeries k₁) (AdjoinRoot (minp₁ S j))
      (PowerSeries.X ^ c₀) * y₁.1), y.2.sub (hc₀ _ y₁.2), ?_⟩
    rw [hsplitD, hy₁', lamHom_algebraMap_mul S j ℓ hℓ, mul_sub]
    have h2 := congrArg Subtype.val hy
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h2
    rw [← h2, map_pow, mul_comm]
  obtain ⟨z₀, hz₀, hD0⟩ := key 0
  have hDint : IsIntegral (PowerSeries S.k) D := by
    rw [hD0, pow_zero, map_one, one_mul]
    exact hz₀
  set t : integralClosure (PowerSeries S.k) S.K' :=
    ⟨algebraMap (PowerSeries S.k) S.K' PowerSeries.X, isIntegral_algebraMap⟩ with ht
  have hmem : ∀ M : ℕ, (⟨D, hDint⟩ : integralClosure (PowerSeries S.k) S.K') ∈
      Ideal.span {t} ^ M := by
    intro M
    obtain ⟨z, hz, hDz⟩ := key M
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ht]
    rw [hDz, map_pow, mul_comm]
  have htop : Ideal.span {t} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_lambda
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {t}) htop
  have h0 : (⟨D, hDint⟩ : integralClosure (PowerSeries S.k) S.K') ∈ ⨅ M, Ideal.span {t} ^ M :=
    Ideal.mem_iInf.2 hmem
  rw [hbot, Ideal.mem_bot] at h0
  have h1 : D = 0 := congrArg Subtype.val h0
  rw [hD, sub_eq_zero] at h1
  exact h1

end Compare2

section FbarLe

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)
variable [Fact (Irreducible (minp₁ S j))] [Fact p.Prime] [CharP k₁ p] [IsSepClosed k₁]

theorem lamTilde_mem_ideal (ℓ : k₁ →+ S.k) (hℓ : ∀ c x, ℓ (j c * x) = c * ℓ x) (a : ℝ)
    {z : MvPowerSeries (Fin n) (AdjoinRoot (minp₁ S j))}
    (hz : z ∈ Ideal.span {g | ∃ b : Fin n →₀ ℕ, a ≤ exponentWeight S.centre.w b ∧
      familyMonomial (fun i => MvPowerSeries.map (iota S j) (S.centre.Y i)) b = g}) :
    lamTilde S j ℓ z ∈ S.centre.ideal a := by
  suffices key : ∀ x, lamTilde S j ℓ (x * z) ∈ S.centre.ideal a by
    have h1 := key 1
    rwa [one_mul] at h1
  induction hz using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    intro x
    have e : familyMonomial (fun i => MvPowerSeries.map (iota S j) (S.centre.Y i)) b =
        MvPowerSeries.map (iota S j) (familyMonomial S.centre.Y b) := by
      simp [familyMonomial, map_prod, map_pow]
    rw [e, lamTilde_mul_map S j ℓ hℓ]
    exact Ideal.mul_mem_left _ _ (S.centre.familyMonomial_mem_ideal hb)
  | zero =>
    intro x
    have h0 : lamTilde S j ℓ (x * 0) = 0 := by
      refine MvPowerSeries.ext fun e => ?_
      rw [coeff_lamTilde, mul_zero, map_zero, map_zero, map_zero]
    rw [h0]
    exact Ideal.zero_mem _
  | add y w _ _ hy hw =>
    intro x
    rw [mul_add, lamTilde_add]
    exact Ideal.add_mem _ (hy x) (hw x)
  | smul c y _ hy =>
    intro x
    rw [smul_eq_mul, ← mul_assoc]
    exact hy _

theorem Fbar_le_map (hj : IsPSeparable p j) (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    (newSetting S j hj).Fbar a ≤ Ideal.map (MvPowerSeries.map j) (S.Fbar a) := by
  let _ : Algebra S.k k₁ := j.toAlgebra
  obtain ⟨N, hN⟩ := S.exists_pow_le_Fbar hw a
  intro h hh
  have hsurj : Function.Surjective (newSetting S j hj).red := by
    intro f
    refine ⟨MvPowerSeries.map (PowerSeries.C (R := k₁)) f, ?_⟩
    refine MvPowerSeries.ext fun e => ?_
    change PowerSeries.constantCoeff (R := k₁) (PowerSeries.C (coeff e f)) = coeff e f
    exact PowerSeries.constantCoeff_C _
  obtain ⟨G₀, hG, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hh
  set G : MvPowerSeries (Fin n) (PowerSeries k₁) := G₀ with hGdef
  refine CoefficientDescent.mem_map_of_forall_linear (S.Fbar a) hN _ fun ℓ => ?_
  have hℓ : ∀ c x, ℓ.toAddMonoidHom (j c * x) = c * ℓ.toAddMonoidHom x := by
    intro c x
    show ℓ (j c * x) = c * ℓ x
    rw [← smul_eq_mul c, ← map_smul, Algebra.smul_def]
    rfl
  have hio : S.io (linLam S ℓ.toAddMonoidHom G) ∈ S.centre.ideal a := by
    rw [io_linLam S j hj ℓ.toAddMonoidHom hℓ G]
    exact lamTilde_mem_ideal S j ℓ.toAddMonoidHom hℓ a hG
  have key : S.red (linLam S ℓ.toAddMonoidHom G) ∈ S.Fbar a :=
    Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 hio)
  have heq : S.red (linLam S ℓ.toAddMonoidHom G) =
      (fun e => ℓ (coeff e ((newSetting S j hj).red G)) : MvPowerSeries (Fin n) S.k) := by
    refine MvPowerSeries.ext fun e => ?_
    change PowerSeries.constantCoeff (R := S.k) (coeff e (linLam S ℓ.toAddMonoidHom G)) =
      ℓ (PowerSeries.constantCoeff (R := k₁) (coeff e G))
    rw [coeff_linLam, linPS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.mk _),
      PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [heq] at key
  exact key

end FbarLe

section Final

variable {p n : ℕ} (S : Setting.{u} p n) {k₁ : Type u} [Field k₁] (j : S.k →+* k₁)
variable [Fact (Irreducible (minp₁ S j))] [Fact p.Prime] [CharP k₁ p] [IsSepClosed k₁]

theorem Fbar_newSetting_eq (hj : IsPSeparable p j) (hw : ∀ i, 0 < S.centre.w i) (a : ℝ) :
    (newSetting S j hj).Fbar a = Ideal.map (MvPowerSeries.map j) (S.Fbar a) :=
  le_antisymm (Fbar_le_map S j hj hw a) (map_Fbar_le S j hj a)

end Final

end SepBaseChange

end LimitLemma

end LargeCharacteristic

end
