import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Conditions
open Polynomial TensorProduct KaehlerDifferential

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
namespace Approximation

variable {R₀ A B : Type u} [CommRing R₀] [CommRing A] [CommRing B] [Algebra R₀ A] [Algebra R₀ B]

noncomputable def evalAlgHom (φ : A →ₐ[R₀] B) : MvPolynomial B A →ₐ[R₀] B :=
  { MvPolynomial.eval₂Hom (φ : A →+* B) (fun b => b) with
    commutes' := fun r => by
      show MvPolynomial.eval₂ (φ : A →+* B) (fun b => b) (algebraMap R₀ (MvPolynomial B A) r) = _
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂_C]
      exact φ.commutes r }

lemma evalAlgHom_C (φ : A →ₐ[R₀] B) (a : A) : evalAlgHom φ (MvPolynomial.C a) = φ a := by
  show MvPolynomial.eval₂ (φ : A →+* B) (fun b => b) (MvPolynomial.C a) = φ a
  rw [MvPolynomial.eval₂_C]
  rfl

lemma evalAlgHom_X (φ : A →ₐ[R₀] B) (b : B) : evalAlgHom φ (MvPolynomial.X b) = b := by
  show MvPolynomial.eval₂ (φ : A →+* B) (fun b => b) (MvPolynomial.X b) = b
  rw [MvPolynomial.eval₂_X]

noncomputable def polynomialExtension (φ : A →ₐ[R₀] B) : Algebra.Extension.{u} R₀ B where
  Ring := MvPolynomial B A
  algebra₂ := (evalAlgHom φ).toAlgebra
  isScalarTower := letI := (evalAlgHom φ).toAlgebra; IsScalarTower.of_algebraMap_eq' (evalAlgHom φ).comp_algebraMap.symm
  σ := MvPolynomial.X
  algebraMap_σ := evalAlgHom_X φ

noncomputable instance instAlgebraRingPolynomialExtension (φ : A →ₐ[R₀] B) : Algebra A (polynomialExtension φ).Ring :=
  inferInstanceAs (Algebra A (MvPolynomial B A))

instance instIsScalarTowerRingPolynomialExtension (φ : A →ₐ[R₀] B) : IsScalarTower R₀ A (polynomialExtension φ).Ring :=
  inferInstanceAs (IsScalarTower R₀ A (MvPolynomial B A))

lemma algebraMap_polynomialExtension (φ : A →ₐ[R₀] B) (a : A) : algebraMap A (polynomialExtension φ).Ring a = MvPolynomial.C a := rfl

lemma algebraMap_polynomialExtension_apply (φ : A →ₐ[R₀] B) (p : (polynomialExtension φ).Ring) : algebraMap (polynomialExtension φ).Ring B p = evalAlgHom φ p := rfl

end Approximation
end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
namespace Approximation

variable {R₀ A B : Type u} [CommRing R₀] [CommRing A] [CommRing B] [Algebra R₀ A] [Algebra R₀ B]

lemma one_tmul_smul_eq (P : Algebra.Extension.{u} R₀ B) (p : P.Ring) (ω : Ω[P.Ring⁄R₀]) :
    ((1 : B) ⊗ₜ[P.Ring] (p • ω) : P.CotangentSpace) = algebraMap P.Ring B p • ((1 : B) ⊗ₜ[P.Ring] ω) := by
  rw [TensorProduct.tmul_smul, algebraMap_smul]

lemma cotangent_mk_mul (P : Algebra.Extension.{u} R₀ B) (p x : P.Ring) (hx : x ∈ P.ker) (hpx : p * x ∈ P.ker) :
    Algebra.Extension.Cotangent.mk (⟨p * x, hpx⟩ : P.ker) =
      algebraMap P.Ring B p • Algebra.Extension.Cotangent.mk (⟨x, hx⟩ : P.ker) := by
  have h1 : (⟨p * x, hpx⟩ : P.ker) = p • (⟨x, hx⟩ : P.ker) := rfl
  rw [h1, map_smul]
  rfl

theorem pow_mul_mem_square_of_derivatives_mem [Algebra.FormallySmooth R₀ A] (φ : A →ₐ[R₀] B) (τ : R₀) (h₃ e : ℕ) {n : ℕ}
    (y : Fin n → A) (dd : Fin n → A → A)
    (hH : ∀ x : Algebra.H1Cotangent R₀ B, (algebraMap R₀ B τ) ^ h₃ • x = 0)
    (hΩ : ∀ a, D R₀ A a = ∑ j, dd j a • D R₀ A (y j))
    (he : ∀ (ω : Ω[B⁄R₀]) (n : ℕ), (algebraMap R₀ B τ) ^ n • ω = 0 → (algebraMap R₀ B τ) ^ e • ω = 0)
    (honto : ∀ (m : ℕ) (b : B), ∃ a, b - φ a ∈ Ideal.span {(algebraMap R₀ B τ) ^ m})
    (m : ℕ) (hm : e ≤ m) (w : A) (hw : φ w ∈ Ideal.span {(algebraMap R₀ B τ) ^ m})
    (hdw : ∀ j, φ (dd j w) ∈ Ideal.span {(algebraMap R₀ B τ) ^ m}) :
    (algebraMap R₀ A τ) ^ h₃ * w ∈
      (Ideal.comap φ (Ideal.span {(algebraMap R₀ B τ) ^ m})) ^ 2 ⊔
        Ideal.span {(algebraMap R₀ A τ) ^ (m - e)} := by
  classical
  haveI hFS : Algebra.FormallySmooth R₀ (polynomialExtension φ).Ring :=
    Algebra.FormallySmooth.comp R₀ A (MvPolynomial B A)
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hw
  choose c hc using fun j => Ideal.mem_span_singleton'.mp (hdw j)
  choose a ha using honto m
  obtain ⟨k, hkdef⟩ : ∃ k : MvPolynomial B A,
      k = MvPolynomial.C w - τ ^ m • (MvPolynomial.X β : MvPolynomial B A) := ⟨_, rfl⟩
  have hk0 : evalAlgHom φ k = 0 := by
    rw [hkdef, map_sub, map_smul, evalAlgHom_C, evalAlgHom_X, Algebra.smul_def, map_pow, ← hβ]
    ring
  have hk : (show (polynomialExtension φ).Ring from k) ∈ (polynomialExtension φ).ker :=
    RingHom.mem_ker.mpr ((algebraMap_polynomialExtension_apply φ k).trans hk0)
  have hDw := congrArg (KaehlerDifferential.map R₀ R₀ A (polynomialExtension φ).Ring) (hΩ w)
  simp only [KaehlerDifferential.map_D, map_sum, map_smul] at hDw
  obtain ⟨v, hv⟩ : ∃ v : (polynomialExtension φ).CotangentSpace,
      (polynomialExtension φ).cotangentComplex (Algebra.Extension.Cotangent.mk ⟨_, hk⟩) =
        (algebraMap R₀ B τ) ^ m • v := by
    refine ⟨∑ j, c j • ((1 : B) ⊗ₜ[(polynomialExtension φ).Ring]
        KaehlerDifferential.D R₀ (polynomialExtension φ).Ring (algebraMap A _ (y j))) -
        (1 : B) ⊗ₜ[(polynomialExtension φ).Ring]
          KaehlerDifferential.D R₀ (polynomialExtension φ).Ring
            (show (polynomialExtension φ).Ring from MvPolynomial.X β), ?_⟩
    rw [Algebra.Extension.cotangentComplex_mk]
    have hk' : (show (polynomialExtension φ).Ring from k) =
        algebraMap A (polynomialExtension φ).Ring w -
          τ ^ m • (show (polynomialExtension φ).Ring from MvPolynomial.X β) := hkdef
    change (1 : B) ⊗ₜ[(polynomialExtension φ).Ring]
      KaehlerDifferential.D R₀ (polynomialExtension φ).Ring (show (polynomialExtension φ).Ring from k) = _
    rw [hk', map_sub, (KaehlerDifferential.D R₀ (polynomialExtension φ).Ring).map_smul, hDw, TensorProduct.tmul_sub, TensorProduct.tmul_sum, smul_sub,
      Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← algebraMap_smul (polynomialExtension φ).Ring (dd j w), one_tmul_smul_eq,
        algebraMap_polynomialExtension_apply, algebraMap_polynomialExtension, evalAlgHom_C, ← hc j,
        mul_smul, smul_comm]
    · rw [TensorProduct.tmul_smul, ← algebraMap_smul B (τ ^ m), map_pow]
  have hzero : (polynomialExtension φ).toKaehler ((algebraMap R₀ B τ) ^ m • v) = 0 := by
    rw [← hv]
    exact ((polynomialExtension φ).exact_cotangentComplex_toKaehler _).mpr ⟨_, rfl⟩
  have he' : (polynomialExtension φ).toKaehler ((algebraMap R₀ B τ) ^ e • v) = 0 := by
    rw [map_smul] at hzero ⊢
    exact he _ m hzero
  obtain ⟨κc, hκc⟩ := ((polynomialExtension φ).exact_cotangentComplex_toKaehler _).mp he'
  obtain ⟨κ, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective κc
  have hmem : Algebra.Extension.Cotangent.mk ⟨_, hk⟩ - (algebraMap R₀ B τ) ^ (m - e) •
      Algebra.Extension.Cotangent.mk κ ∈ LinearMap.ker (polynomialExtension φ).cotangentComplex := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hκc, hv, smul_smul, ← pow_add,
      Nat.sub_add_cancel hm, sub_self]
  have hkill : (algebraMap R₀ B τ) ^ h₃ • (Algebra.Extension.Cotangent.mk ⟨_, hk⟩ -
      (algebraMap R₀ B τ) ^ (m - e) • Algebra.Extension.Cotangent.mk κ) = 0 := by
    let x : (polynomialExtension φ).H1Cotangent :=
      (⟨_, hmem⟩ : LinearMap.ker (polynomialExtension φ).cotangentComplex)
    have h2 : (algebraMap R₀ B τ) ^ h₃ • x = 0 := by
      apply (polynomialExtension φ).equivH1CotangentOfFormallySmooth.injective
      rw [LinearEquiv.map_smul, LinearEquiv.map_zero]
      exact hH _
    exact congrArg Subtype.val h2
  have hT : algebraMap (polynomialExtension φ).Ring B (algebraMap R₀ (polynomialExtension φ).Ring τ) =
      algebraMap R₀ B τ :=
    (IsScalarTower.algebraMap_apply R₀ (polynomialExtension φ).Ring B τ).symm
  have hz1 : algebraMap R₀ (polynomialExtension φ).Ring τ ^ h₃ *
      (show (polynomialExtension φ).Ring from k) ∈ (polynomialExtension φ).ker :=
    Ideal.mul_mem_left _ _ hk
  have hz3 : algebraMap R₀ (polynomialExtension φ).Ring τ ^ (m - e) * κ.1 ∈
      (polynomialExtension φ).ker := Ideal.mul_mem_left _ _ κ.2
  have hz2 : algebraMap R₀ (polynomialExtension φ).Ring τ ^ h₃ *
      (algebraMap R₀ (polynomialExtension φ).Ring τ ^ (m - e) * κ.1) ∈ (polynomialExtension φ).ker :=
    Ideal.mul_mem_left _ _ hz3
  have hz : algebraMap R₀ (polynomialExtension φ).Ring τ ^ h₃ * (show (polynomialExtension φ).Ring from k) -
      algebraMap R₀ (polynomialExtension φ).Ring τ ^ h₃ *
        (algebraMap R₀ (polynomialExtension φ).Ring τ ^ (m - e) * κ.1) ∈
      (polynomialExtension φ).ker ^ 2 := by
    refine (Algebra.Extension.Cotangent.mk_eq_zero_iff ⟨_, sub_mem hz1 hz2⟩).mp ?_
    have e1 : (⟨_, sub_mem hz1 hz2⟩ : (polynomialExtension φ).ker) = ⟨_, hz1⟩ - ⟨_, hz2⟩ := rfl
    rw [e1, map_sub, cotangent_mk_mul _ _ _ hk hz1, cotangent_mk_mul _ _ _ hz3 hz2,
      cotangent_mk_mul _ _ _ κ.2 hz3, map_pow, map_pow, hT, ← smul_sub]
    exact hkill
  let s : MvPolynomial B A →ₐ[A] A := MvPolynomial.aeval a
  have hsK : ∀ p : MvPolynomial B A, evalAlgHom φ p = 0 →
      s p ∈ Ideal.comap φ (Ideal.span {(algebraMap R₀ B τ) ^ m}) := by
    intro p hp
    have hring : (Ideal.Quotient.mk (Ideal.span {(algebraMap R₀ B τ) ^ m})).comp
        ((φ : A →+* B).comp (s : MvPolynomial B A →+* A)) =
        (Ideal.Quotient.mk (Ideal.span {(algebraMap R₀ B τ) ^ m})).comp
          (evalAlgHom φ : MvPolynomial B A →+* B) := by
      refine MvPolynomial.ringHom_ext (fun x => ?_) (fun b => ?_)
      · simp [s, evalAlgHom_C]
      · simp only [RingHom.comp_apply, RingHom.coe_coe, s, MvPolynomial.aeval_X, evalAlgHom_X]
        exact Ideal.Quotient.eq.mpr (by rw [← neg_sub]; exact neg_mem (ha b))
    have h2 := congrArg (fun f => f p) hring
    simp only [RingHom.comp_apply, RingHom.coe_coe, hp, map_zero] at h2
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  have hmapK : Ideal.map (s : MvPolynomial B A →+* A) ((polynomialExtension φ).ker ^ 2) ≤
      (Ideal.comap φ (Ideal.span {(algebraMap R₀ B τ) ^ m})) ^ 2 := by
    refine le_trans (le_of_eq (Ideal.map_pow _ _ 2)) (Ideal.pow_right_mono ?_ 2)
    exact Ideal.map_le_iff_le_comap.mpr fun p hp => hsK p (RingHom.mem_ker.mp hp)
  have hsz : s (algebraMap R₀ (MvPolynomial B A) τ ^ h₃ * k -
      algebraMap R₀ (MvPolynomial B A) τ ^ h₃ *
        (algebraMap R₀ (MvPolynomial B A) τ ^ (m - e) * (show MvPolynomial B A from κ.1))) ∈
      (Ideal.comap φ (Ideal.span {(algebraMap R₀ B τ) ^ m})) ^ 2 :=
    hmapK (Ideal.mem_map_of_mem _ hz)
  have hsT : s (algebraMap R₀ (MvPolynomial B A) τ) = algebraMap R₀ A τ := by
    rw [MvPolynomial.algebraMap_apply]
    simp [s]
  have hsk : s k = w - algebraMap R₀ A τ ^ m * a β := by
    rw [hkdef, map_sub, Algebra.smul_def, map_mul, map_pow, map_pow, hsT]
    simp [s]
  rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, hsT, hsk] at hsz
  have hpow : algebraMap R₀ A τ ^ m = algebraMap R₀ A τ ^ (m - e) * algebraMap R₀ A τ ^ e := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have key : algebraMap R₀ A τ ^ h₃ * w =
      (algebraMap R₀ A τ ^ h₃ * (w - algebraMap R₀ A τ ^ m * a β) -
        algebraMap R₀ A τ ^ h₃ * (algebraMap R₀ A τ ^ (m - e) * s (show MvPolynomial B A from κ.1))) +
      algebraMap R₀ A τ ^ (m - e) * (algebraMap R₀ A τ ^ h₃ * algebraMap R₀ A τ ^ e * a β +
        algebraMap R₀ A τ ^ h₃ * s (show MvPolynomial B A from κ.1)) := by
    linear_combination (algebraMap R₀ A τ ^ h₃ * a β) * hpow
  rw [key]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hsz)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨_, mul_comm _ _⟩))

end Approximation
end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
