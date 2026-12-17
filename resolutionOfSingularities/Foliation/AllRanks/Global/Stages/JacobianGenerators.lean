import Foliation.AllRanks.Global.Stages.PresentationsAndZigzags

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe v

namespace Foliation.AllRanks.Global.Stages.JacobianGenerators

open MvPolynomial

theorem aeval_add_eq_of_mul_eq_zero {A : Type*} [CommRing A] {E : Type*} [CommRing E] [Algebra A E] {n : ℕ}
    (w e : Fin n → E) (he : ∀ j k, e j * e k = 0) (g : MvPolynomial (Fin n) A) :
    aeval (w + e) g = aeval w g + ∑ k, aeval w (pderiv k g) * e k := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hS : (∑ k, aeval w (pderiv k p) * e k) * e i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero (fun k _ => by rw [mul_assoc, he, mul_zero])
    have h2 : ∑ k, aeval w (pderiv k (p * X i)) * e k =
        (∑ k, aeval w (pderiv k p) * e k) * w i + aeval w p * e i := by
      have : ∀ k, aeval w (pderiv k (p * X i)) * e k =
          aeval w (pderiv k p) * e k * w i + (if i = k then aeval w p * e k else 0) := by
        intro k
        rw [pderiv_mul, pderiv_X, Pi.single_apply]
        split_ifs with h
        · subst h; simp only [map_add, map_mul, aeval_X, map_one]; ring
        · simp only [map_add, map_mul, aeval_X, map_zero]; ring
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_mul,
        Finset.sum_ite_eq]
      simp
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, h2, Pi.add_apply]
    linear_combination hS

theorem exists_aeval_eq_zero_derivative_ne_zero {A B : Type*} [CommRing A] [IsDomain A] [CharZero A] [CommRing B] [IsDomain B] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B)) (x : B) (hx : IsAlgebraic A x) :
    ∃ p : Polynomial A, Polynomial.aeval x p = 0 ∧ Polynomial.aeval x (Polynomial.derivative p) ≠ 0 := by
  classical
  have hex : ∃ d, ∃ p : Polynomial A, p ≠ 0 ∧ Polynomial.aeval x p = 0 ∧ p.natDegree = d := by
    obtain ⟨p, hp0, hp⟩ := hx; exact ⟨_, p, hp0, hp, rfl⟩
  obtain ⟨p, hp0, hp, hd⟩ := Nat.find_spec hex
  refine ⟨p, hp, fun h' => ?_⟩
  have hnd : p.natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.aeval_C] at hp
    apply hp0
    rw [hc, (map_eq_zero_iff _ hinj).mp hp, map_zero]
  have hder0 : Polynomial.derivative p ≠ 0 := Polynomial.derivative_ne_zero.mpr hnd
  have hlt := Polynomial.natDegree_derivative_lt hnd
  rw [hd] at hlt
  exact Nat.find_min hex hlt ⟨_, hder0, h', rfl⟩

theorem formallyEtale_fractionRing_of_isAlgebraic {A B : Type v} [CommRing A] [IsDomain A] [CharZero A] [CommRing B]
    [IsDomain B] [Algebra A B] (hinj : Function.Injective (algebraMap A B))
    [Algebra.IsAlgebraic A B] : Algebra.FormallyEtale A (FractionRing B) := by
  haveI : FaithfulSMul A (FractionRing B) := (faithfulSMul_iff_algebraMap_injective A _).mpr (by
    rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
    exact (IsFractionRing.injective B _).comp hinj)
  letI := FractionRing.liftAlgebra A (FractionRing B)
  haveI : Algebra.IsAlgebraic A (FractionRing B) :=
    (IsFractionRing.isAlgebraic_iff' A B (FractionRing B)).mp inferInstance
  haveI : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) :=
    Algebra.IsAlgebraic.extendScalars (R := A) (IsFractionRing.injective A (FractionRing A))
  haveI : CharZero (FractionRing A) := charZero_of_inj_zero (fun m hm => by
    rw [← map_natCast (algebraMap A (FractionRing A)),
      (map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)))] at hm
    exact_mod_cast hm)
  haveI : Algebra.FormallyEtale (FractionRing A) (FractionRing B) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  exact Algebra.FormallyEtale.comp A (FractionRing A) (FractionRing B)

end Foliation.AllRanks.Global.Stages.JacobianGenerators

namespace Foliation.AllRanks.Global.Stages

open MvPolynomial JacobianGenerators

set_option maxHeartbeats 900000 in
theorem existsJacobianGenerators : ExistsJacobianGenerators.{v} := by
  intro A B _ _ _ ρ n δ cT pi b hP
  classical
  haveI := hP.isDomain_source; haveI := hP.isDomain_target; haveI := hP.isNoetherianRing_source; haveI := hP.isAlgebraic
  haveI : CharZero A := charZero_of_inj_zero (fun m hm => by
    by_contra h
    have := hP.natCast_isUnit m h
    rw [hm] at this
    exact not_isUnit_zero this)
  choose p hp hp' using fun j => exists_aeval_eq_zero_derivative_ne_zero hP.injective_algebraMap (b j) (Algebra.IsAlgebraic.isAlgebraic (b j))
  let R := MvPolynomial (Fin n) A
  let f : Fin n → R := fun j => Polynomial.aeval (X j) (p j)
  let d : Fin n → B := fun j => Polynomial.aeval (b j) (Polynomial.derivative (p j))
  have hfb : ∀ j, aeval b (f j) = 0 := by
    intro j
    show aeval b (Polynomial.aeval (X j) (p j)) = 0
    rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hp j
  have hpd : ∀ j k, pderiv k (f j) =
      if j = k then Polynomial.aeval (X j) (Polynomial.derivative (p j)) else 0 := by
    intro j k
    show pderiv k (Polynomial.aeval (X j) (p j)) = _
    rw [Derivation.map_aeval, pderiv_X, Pi.single_apply, smul_eq_mul]
    split_ifs with h <;> simp
  have hpdb : ∀ j k, aeval b (pderiv k (f j)) = if j = k then d j else 0 := by
    intro j k
    rw [hpd]
    split_ifs
    · show aeval b (Polynomial.aeval (X j) _) = _
      rw [← Polynomial.aeval_algHom_apply, aeval_X]
    · simp
  have hmemP : ∀ y : R, y ∈ presentationKer (A := A) b ↔ aeval b y = 0 := fun y => RingHom.mem_ker
  refine ⟨f, fun j => (hmemP _).mpr (hfb j), ?_, ?_⟩
  ·
    have hJ : (Matrix.of fun i j => pderiv j (f i)) =
        Matrix.diagonal (fun j => Polynomial.aeval (X j) (Polynomial.derivative (p j)) : Fin n → R) := by
      ext i j
      rw [Matrix.of_apply, Matrix.diagonal_apply, hpd]
    rw [hJ, Matrix.det_diagonal, hmemP, map_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    show aeval b (Polynomial.aeval (X j) _) ≠ 0
    rw [← Polynomial.aeval_algHom_apply, aeval_X]; exact hp' j
  ·
    intro y hy
    let P : Ideal R := presentationKer (A := A) b
    haveI hPp : P.IsPrime := RingHom.ker_isPrime _
    let Rl := Localization.AtPrime P
    let K := FractionRing B
    let β : B →ₐ[A] K := IsScalarTower.toAlgHom A B K
    let g : R →ₐ[A] K := β.comp (aeval b)
    have hβinj : Function.Injective β := IsFractionRing.injective B K
    have hunit : ∀ z : P.primeCompl, IsUnit (g z) := by
      intro z
      refine isUnit_iff_ne_zero.mpr ?_
      show β (aeval b (z : R)) ≠ 0
      rw [map_ne_zero_iff _ hβinj]
      exact fun h => z.2 ((hmemP _).mpr h)
    let ψ : Rl →ₐ[A] K := IsLocalization.liftAlgHom (M := P.primeCompl) hunit
    have hψ : ∀ z : R, ψ (algebraMap R Rl z) = g z := fun z => IsLocalization.lift_eq hunit z
    have hsurjb : Function.Surjective (aeval (R := A) b) := by
      intro x
      have : x ∈ (aeval (R := A) b).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval, hP.adjoin_eq_top]; trivial
      exact (AlgHom.mem_range _).mp this
    have hψs : Function.Surjective ψ := by
      intro k
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) k
      obtain ⟨X', hX'⟩ := hsurjb x
      obtain ⟨S', hS'⟩ := hsurjb (s : B)
      have hS'P : S' ∉ P := by
        intro h; rw [hmemP, hS'] at h; exact nonZeroDivisors.coe_ne_zero s h
      refine ⟨IsLocalization.mk' Rl X' (⟨S', hS'P⟩ : P.primeCompl), ?_⟩
      show IsLocalization.lift hunit (IsLocalization.mk' Rl X' (⟨S', hS'P⟩ : P.primeCompl)) = _
      rw [IsLocalization.lift_mk'_spec]
      show β (aeval b X') = β (aeval b S') * _
      rw [hX', hS']
      exact (IsLocalization.mk'_spec' K x s).symm
    let m := IsLocalRing.maximalIdeal Rl
    have hker : RingHom.ker (ψ : Rl →+* K) = m :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (ψ : Rl →+* K) hψs)
    have hψm : ∀ z, ψ z = 0 ↔ z ∈ m := by
      intro z; rw [← hker]; exact RingHom.mem_ker.symm
    let ψb : (Rl ⧸ m ^ 2) →ₐ[A] K := Ideal.Quotient.liftₐ (m ^ 2) ψ
      (fun a ha => (hψm a).mpr (Ideal.pow_le_self two_ne_zero ha))
    have hψb : ∀ z, ψb (Ideal.Quotient.mk _ z) = ψ z := fun z => rfl
    have hψbs : Function.Surjective ψb := by
      intro k; obtain ⟨z, rfl⟩ := hψs k; exact ⟨Ideal.Quotient.mk _ z, hψb z⟩
    have hsq : ∀ x y : Rl ⧸ m ^ 2, ψb x = 0 → ψb y = 0 → x * y = 0 := by
      intro x y hx hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hψb, hψm] at hx hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
      exact Ideal.mul_mem_mul hx hy
    have hnil : IsNilpotent (RingHom.ker (ψb : (Rl ⧸ m ^ 2) →+* K)) := by
      refine ⟨2, ?_⟩
      rw [pow_two (RingHom.ker (ψb : (Rl ⧸ m ^ 2) →+* K)), Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      exact (Ideal.mem_bot).mpr (hsq x y (RingHom.mem_ker.mp hx) (RingHom.mem_ker.mp hy))
    haveI : Algebra.FormallyEtale A K := formallyEtale_fractionRing_of_isAlgebraic hP.injective_algebraMap
    let s : K →ₐ[A] (Rl ⧸ m ^ 2) :=
      Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) ψb hψbs hnil
    have hs : ∀ k, ψb (s k) = k := fun k =>
      Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A K) ψb hψbs hnil k
    let ι : R →ₐ[A] (Rl ⧸ m ^ 2) := (Ideal.Quotient.mkₐ A (m ^ 2)).comp (IsScalarTower.toAlgHom A R Rl)
    have hιψ : ∀ z, ψb (ι z) = β (aeval b z) := fun z => by
      show ψb (Ideal.Quotient.mk _ (algebraMap R Rl z)) = _
      rw [hψb, hψ]; rfl
    let s' : B →ₐ[A] (Rl ⧸ m ^ 2) := s.comp β
    let w : Fin n → Rl ⧸ m ^ 2 := fun j => s' (b j)
    let e : Fin n → Rl ⧸ m ^ 2 := fun j => ι (X j) - w j
    have hψe : ∀ j, ψb (e j) = 0 := by
      intro j
      show ψb (ι (X j) - s (β (b j))) = 0
      rw [map_sub, hιψ, aeval_X, hs, sub_self]
    have he : ∀ j k, e j * e k = 0 := fun j k => hsq _ _ (hψe j) (hψe k)
    have hw : ∀ h : R, aeval w h = s' (aeval b h) := fun h => by
      rw [← AlgHom.comp_apply, comp_aeval]
    have hι : ∀ h : R, ι h = aeval (w + e) h := by
      intro h
      have hwe : w + e = fun j => ι (X j) := by
        funext j; simp only [e, Pi.add_apply]; abel
      rw [hwe]; exact DFunLike.congr_fun (aeval_unique ι) h
    have htay : ∀ h : R, ι h = s' (aeval b h) + ∑ k, s' (aeval b (pderiv k h)) * e k := by
      intro h; rw [hι, aeval_add_eq_of_mul_eq_zero w e he, hw]; simp only [hw]
    have hfe : ∀ j, ι (f j) = s' (d j) * e j := by
      intro j
      rw [htay, hfb, map_zero, zero_add]
      simp only [hpdb, apply_ite s', map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have hdK : ∀ j, β (d j) ≠ 0 := fun j => (map_ne_zero_iff _ hβinj).mpr (hp' j)
    have heinv : ∀ j, e j = s ((β (d j))⁻¹) * ι (f j) := by
      intro j
      rw [hfe, ← mul_assoc]
      show e j = s (β (d j))⁻¹ * s (β (d j)) * e j
      rw [← map_mul, inv_mul_cancel₀ (hdK j), map_one, one_mul]
    have hspan : ∀ y ∈ P, ι y ∈ Ideal.span (Set.range (fun k => ι (f k))) := by
      intro y hy
      rw [htay, (hmemP y).mp hy, map_zero, zero_add]
      refine Ideal.sum_mem _ (fun k _ => ?_)
      rw [heinv k, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    let N : Ideal Rl := Ideal.span (Set.range fun k => algebraMap R Rl (f k))
    have hN : ∀ y ∈ P, algebraMap R Rl y ∈ N ⊔ m • m := by
      intro y hy
      have h1 : Ideal.span (Set.range fun k => ι (f k)) = N.map (Ideal.Quotient.mk (m ^ 2)) := by
        rw [Ideal.map_span, ← Set.range_comp]; rfl
      have h2 := hspan y hy
      rw [h1, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h2
      obtain ⟨t, ht, hte⟩ := h2
      have h3 : algebraMap R Rl y - t ∈ m ^ 2 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, hte, sub_eq_zero]; rfl
      rw [Ideal.smul_eq_mul, ← pow_two]
      have hsum : t + (algebraMap R Rl y - t) ∈ N ⊔ m ^ 2 := Submodule.add_mem_sup ht h3
      rwa [add_sub_cancel] at hsum
    have hmle : m ≤ N := by
      have hle : P.map (algebraMap R Rl) ≤ N ⊔ m • m :=
        Ideal.map_le_iff_le_comap.mpr (fun y hy => hN y hy)
      rw [Localization.AtPrime.map_eq_maximalIdeal] at hle
      have hfg : m.FG := by
        show (IsLocalRing.maximalIdeal Rl).FG
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.FG.map (IsNoetherian.noetherian P) _
      exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg
        (IsLocalRing.maximalIdeal_le_jacobson _) hle
    have hyN : algebraMap R Rl y ∈ N := hmle (by
      show algebraMap R Rl y ∈ IsLocalRing.maximalIdeal Rl
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hy)
    have hNmap : N = (Ideal.span (Set.range f)).map (algebraMap R Rl) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [hNmap, IsLocalization.mem_map_algebraMap_iff P.primeCompl Rl] at hyN
    obtain ⟨⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩, hxe⟩ := hyN
    simp only at hxe
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl Rl] at hxe
    obtain ⟨⟨c, hc⟩, hce⟩ := hxe
    refine ⟨c * x2, P.primeCompl.mul_mem hc hx2, ?_⟩
    have : c * x2 * y = c * x1 := by simp only at hce; rw [← hce]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ hx1

end Foliation.AllRanks.Global.Stages

end
