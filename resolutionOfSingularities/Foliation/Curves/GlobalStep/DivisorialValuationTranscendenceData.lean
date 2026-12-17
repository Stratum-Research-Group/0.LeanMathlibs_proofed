import Foliation.Curves.GlobalStep.StandardValuationFacts
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra Statement.CompleteModels MvPolynomial

universe u

section

theorem exists_var_map_notMem_of_height_eq_one {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] {s : ℕ}
    (g : MvPolynomial (Fin s) k →ₐ[k] A) (hinj : Function.Injective g) (hint : g.IsIntegral)
    (P : Ideal A) [hP : P.IsPrime] (hht : P.height = 1) :
    ∃ i : Fin s, ∀ Q : MvPolynomial (Fin s) k, Q ≠ 0 → Q.degreeOf i = 0 → g Q ∉ P := by
  let B := MvPolynomial (Fin s) k
  let _ : Algebra B A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral B A := ⟨fun a => hint a⟩
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hinj
  let p : Ideal B := P.comap (algebraMap B A)
  have hpP : p.IsPrime := Ideal.comap_isPrime _ P
  have hPne : P ≠ ⊥ := by
    intro h; rw [← Ideal.height_eq_zero_iff_eq_bot, hht] at h; simp at h
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hPne
  have hp0 : p ≠ ⊥ := Ideal.comap_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfp, hfprime⟩ := hpP.exists_mem_prime_of_ne_bot hp0
  have hf0 : f ≠ 0 := hfprime.ne_zero
  have hspan : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf0).mpr hfprime
  have hpeq : p = Ideal.span {f} := by
    by_contra hne
    have hlt : Ideal.span {f} < p :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem p).mpr hfp) (Ne.symm hne)
    have : P.LiesOver p := ⟨rfl⟩
    obtain ⟨Q, hQP, hQ, hQo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (p := Ideal.span {f}) P hlt
    have hQ0 : Q ≠ ⊥ := by
      intro h
      have h1 : Ideal.span {f} = Q.under B := hQo.over
      rw [h, Ideal.under, Ideal.comap_bot_of_injective (algebraMap B A) hinj] at h1
      exact hf0 (Ideal.span_singleton_eq_bot.mp h1)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hQP
    have h2 : Q.height ≠ 0 := by rw [Ne, Ideal.height_eq_zero_iff_eq_bot]; exact hQ0
    rw [hht] at h1
    have hQt : Q.height ≠ ⊤ := ne_top_of_le_ne_top (by rw [hht]; simp) (Ideal.height_mono hQP.le)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hQt
    rw [← hn] at h1 h2
    have : n + 1 ≤ 1 := by exact_mod_cast h1
    have : n ≠ 0 := by exact_mod_cast h2
    omega
  have hvar : ∃ i, f.degreeOf i ≠ 0 := by
    by_contra h
    push Not at h
    have hv : f.vars = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr (h i)
    rw [vars_eq_empty_iff_eq_C] at hv
    have hc : f.coeff 0 ≠ 0 := by intro hc; rw [hc, C_0] at hv; exact hf0 hv
    apply hfprime.not_isUnit
    rw [hv]
    exact (IsUnit.mk0 _ hc).map C
  obtain ⟨i, hi⟩ := hvar
  refine ⟨i, fun Q hQ hQi hgQ => ?_⟩
  have hQp : Q ∈ p := hgQ
  rw [hpeq, Ideal.mem_span_singleton'] at hQp
  obtain ⟨h, rfl⟩ := hQp
  have hh0 : h ≠ 0 := by rintro rfl; exact hQ (zero_mul _)
  rw [degreeOf_mul_eq hh0 hf0] at hQi
  omega

end

theorem divisorialValuationHasCoordinates : DivisorialValuationHasCoordinates := by
  intro k K _ _ _ _ μ hμ
  obtain ⟨-, hsurj, A, hfg, -, hfrac, P, hP, hht, hval⟩ := hμ
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨i, hi⟩ := exists_var_map_notMem_of_height_eq_one g hinj hint P hht
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by have := i.pos; omega⟩
  let b : Fin (m + 1) → K := fun j => (g (X j) : K)
  have hcomp : ∀ Q : MvPolynomial (Fin (m + 1)) k, aeval b Q = (g Q : K) := by
    intro Q
    have : (aeval b : MvPolynomial (Fin (m + 1)) k →ₐ[k] K) = A.val.comp g :=
      MvPolynomial.algHom_ext (fun j => by simp [b])
    rw [this]; rfl
  have hind : AlgebraicIndependent k b := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : (aeval b : MvPolynomial (Fin (m + 1)) k → K) = fun Q => (g Q : K) := _root_.funext hcomp
    rw [this]
    exact Subtype.val_injective.comp hinj
  refine ⟨m, b, ?_, ?_⟩
  · rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    let S := Algebra.adjoin k (Set.range b)
    let φ : MvPolynomial (Fin (m + 1)) k →ₐ[k] S :=
      aeval (fun j => ⟨b j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
    have hφ : ∀ Q, algebraMap S K (φ Q) = (g Q : K) := by
      intro Q
      have : (S.val.comp φ) = A.val.comp g := MvPolynomial.algHom_ext (fun j => by simp [φ, b])
      exact congrArg (fun F => F Q) this
    have hA : ∀ a : A, IsIntegral S (a : K) := by
      intro a
      obtain ⟨p, hpm, hp⟩ := hint a
      refine ⟨p.map φ.toRingHom, hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap S K).comp φ.toRingHom = A.val.toRingHom.comp g.toRingHom :=
        RingHom.ext hφ
      rw [this]
      have h := Polynomial.hom_eval₂ p g.toRingHom (A.val : A →+* K) a
      rw [hp, map_zero] at h
      exact h.symm
    refine ⟨fun z => ?_⟩
    obtain ⟨a, ha, c, hc, -, rfl⟩ := hfrac z
    rw [div_eq_mul_inv]
    exact ((hA ⟨a, ha⟩).isAlgebraic).mul ((hA ⟨c, hc⟩).isAlgebraic.inv)
  · obtain ⟨f, hf⟩ := hsurj 1
    refine ⟨f, by rw [hf]; rfl, fun j => (g (X (i.succAbove j)) : K), fun Q hQ => ?_⟩
    have hy : aeval (fun j => (g (X (i.succAbove j)) : K)) Q = (g (rename i.succAbove Q) : K) := by
      rw [← hcomp, aeval_rename]; rfl
    rw [hy]
    set a : A := g (rename i.succAbove Q) with ha_def
    have hR0 : rename i.succAbove Q ≠ 0 := fun h =>
      hQ (rename_injective _ (Fin.succAbove_right_injective) (by rw [h, map_zero]))
    have hRi : (rename i.succAbove Q).degreeOf i = 0 := by
      by_contra h0
      have h : (rename i.succAbove Q).degreeOf i ≠ 0 := h0
      rw [← mem_vars_iff_degreeOf_ne_zero] at h
      classical
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact Fin.succAbove_ne i j hj
    have haP : a ∉ P := hi _ hR0 hRi
    have ha0 : (a : K) ≠ 0 := fun h => haP ((show a = 0 from Subtype.ext h) ▸ P.zero_mem)
    have h1 : 0 ≤ μ (a : K) := by
      have : (a : K) ∈ localizationSet k A P := ⟨a, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩
      rw [← hval] at this; exact this
    have h2 : 0 ≤ μ ((a : K)⁻¹) := by
      have : (a : K)⁻¹ ∈ localizationSet k A P := ⟨1, a, haP, by simp⟩
      rw [← hval] at this; exact this
    have h3 : μ (a : K) + μ ((a : K)⁻¹) = 0 := by
      rw [← AddValuation.map_mul, mul_inv_cancel₀ ha0, AddValuation.map_one]
    exact ((add_eq_zero_iff_of_nonneg h1 h2).1 h3).1

end Foliation.Curves.GlobalStep
