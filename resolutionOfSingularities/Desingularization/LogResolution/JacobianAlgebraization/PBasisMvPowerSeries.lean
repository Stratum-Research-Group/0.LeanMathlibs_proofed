import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.JacobianAlgebraization.JacobianCriterionDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.JacobianResolution.JacobianCriterion
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] [CharP A p]

theorem IsPBasis.isPIndependent {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}
    (h : IsPBasis p t) : IsPIndependent p t := by
  intro a ha I
  have h0 : (0 : R) = ∑ I, pMonomial p t I * (0 : (ι → Fin p) → R) I ^ p := by simp [hp.out.ne_zero]
  have := (h 0).unique ha.symm h0
  rw [this]; rfl

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : ι → R} (h : IsPBasis p t) (e : κ ≃ ι) : IsPBasis p (t ∘ e) := by
  let E : (κ → Fin p) ≃ (ι → Fin p) := e.arrowCongr (Equiv.refl _)
  have hm : ∀ I, pMonomial p (t ∘ e) I = pMonomial p t (E I) := fun I => by
    unfold pMonomial
    exact Fintype.prod_equiv e _ _ fun k => by simp [E]
  have hs : ∀ a : (ι → Fin p) → R, ∑ I, pMonomial p (t ∘ e) I * a (E I) ^ p = ∑ I, pMonomial p t I * a I ^ p := fun a =>
    Fintype.sum_equiv E _ _ fun I => by rw [hm]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I => a (E I), by simpa [hs] using ha, fun b hb => ?_⟩
  have : (fun I => b (E.symm I)) = a := hu _ (by
    beta_reduce; rw [← hs]; simpa using hb)
  funext I; rw [← this]; simp

section
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

noncomputable def exponent (J : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (J i : ℕ)
@[simp] theorem exponent_apply (J : σ → Fin p) (i : σ) : exponent J i = J i := rfl
noncomputable def exponentMod (e : σ →₀ ℕ) : σ → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hp.out.pos⟩
noncomputable def exponentDiv (p : ℕ) (e : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => e i / p
theorem exponent_exponentMod_add_smul_exponentDiv (e : σ →₀ ℕ) : e = exponent (exponentMod (p := p) e) + p • exponentDiv p e := by
  ext i; simp [exponentMod, exponentDiv, Nat.mod_add_div]
theorem exponentMod_exponent_add_smul (J : σ → Fin p) (d : σ →₀ ℕ) : exponentMod (p := p) (exponent J + p • d) = J := by
  funext i; ext; simp [exponentMod, Nat.mod_eq_of_lt (J i).2]
theorem exponentDiv_exponent_add_smul (J : σ → Fin p) (d : σ →₀ ℕ) : exponentDiv p (exponent J + p • d) = d := by
  ext i; simp [exponentDiv, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (J i).2]

open MvPowerSeries in
theorem pMonomial_mvPowerSeries_eq_monomial (t : ι → A) (K : ι ⊕ σ → Fin p) :
    pMonomial p (Sum.elim (fun i => (C (t i) : MvPowerSeries σ A)) X) K =
      monomial (exponent fun j => K (Sum.inr j)) (pMonomial p t fun i => K (Sum.inl i)) := by
  unfold pMonomial
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, X_pow_eq, prod_monomial, Finset.prod_const_one, ← map_pow, ← map_prod]
  rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  congr 2
  ext j; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

open MvPowerSeries in
theorem coeff_exponent_add_smul_sum_pMonomial_mul_pow (t : ι → A) (a : (ι ⊕ σ → Fin p) → MvPowerSeries σ A) (J : σ → Fin p) (d : σ →₀ ℕ) :
    coeff (exponent J + p • d) (∑ K, pMonomial p (Sum.elim (fun i => (C (t i) : MvPowerSeries σ A)) X) K * a K ^ p) =
      ∑ I, pMonomial p t I * coeff d (a (Sum.elim I J)) ^ p := by
  have hp0 := hp.out.ne_zero
  rw [map_sum, ← (Equiv.sumArrowEquivProdArrow ι σ (Fin p)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_eq_single J]
  · rw [pMonomial_mvPowerSeries_eq_monomial, ← map_frobenius_expand p hp0]
    change coeff (exponent J + p • d) (monomial (exponent J) (pMonomial p t I) * _) = _
    rw [coeff_add_monomial_mul, coeff_map, coeff_expand_smul, frobenius_def]; rfl
  · intro J' _ hJ
    rw [pMonomial_mvPowerSeries_eq_monomial, ← map_frobenius_expand p hp0]
    change coeff (exponent J + p • d) (monomial (exponent J') (pMonomial p t I) * _) = _
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hJ
      rw [coeff_map, coeff_expand_of_not_dvd (i := i), map_zero, mul_zero]
      rintro ⟨c, hc⟩
      have h1 := hle i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply, exponent_apply, Finsupp.smul_apply, smul_eq_mul] at hc h1
      have h2 : (J i : ℕ) + p * d i = J' i + p * c := by omega
      have h3 := congrArg (· % p) h2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J i).2, Nat.mod_eq_of_lt (J' i).2] at h3
      exact hi (Fin.ext h3.symm)
    · rfl
  · simp

open MvPowerSeries in
theorem isPIndependent_mvPowerSeries {t : ι → A} (h : IsPBasis p t) :
    IsPIndependent p (Sum.elim (fun i => (C (t i) : MvPowerSeries σ A)) X) := by
  intro a ha K
  ext d
  have h1 := coeff_exponent_add_smul_sum_pMonomial_mul_pow t a (fun j => K (Sum.inr j)) d
  rw [ha, map_zero] at h1
  have := IsPBasis.isPIndependent h _ h1.symm fun i => K (Sum.inl i)
  rwa [show Sum.elim (fun i => K (Sum.inl i)) (fun j => K (Sum.inr j)) = K from by funext x; cases x <;> rfl] at this

open MvPowerSeries in
theorem isPBasis_mvPowerSeries {t : ι → A} (h : IsPBasis p t) : IsPBasis p (Sum.elim (fun i => (C (t i) : MvPowerSeries σ A)) X) := by
  have : CharP (MvPowerSeries σ A) p := charP_of_injective_ringHom (f := C) C_injective p
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (isPIndependent_mvPowerSeries h) fun f => ?_
  choose c hc _ using h
  let a : (ι ⊕ σ → Fin p) → MvPowerSeries σ A :=
    fun K => fun d => c (coeff (exponent (fun j => K (Sum.inr j)) + p • d) f) fun i => K (Sum.inl i)
  refine ⟨a, ?_⟩
  ext e
  rw [exponent_exponentMod_add_smul_exponentDiv (p := p) e, coeff_exponent_add_smul_sum_pMonomial_mul_pow]
  exact hc _

open MvPolynomial in
theorem isPBasis_mvPolynomial {t : ι → A} (h : IsPBasis p t) : IsPBasis p (Sum.elim (fun i => (C (t i) : MvPolynomial σ A)) X) := by
  have : CharP (MvPolynomial σ A) p := charP_of_injective_ringHom (f := C) (C_injective σ A) p
  have hco : ∀ a : (ι ⊕ σ → Fin p) → MvPolynomial σ A,
      ((∑ K, pMonomial p (Sum.elim (fun i => (C (t i) : MvPolynomial σ A)) X) K * a K ^ p : MvPolynomial σ A) :
        MvPowerSeries σ A) = ∑ K, pMonomial p (Sum.elim (fun i => (MvPowerSeries.C (t i) : MvPowerSeries σ A))
          MvPowerSeries.X) K * (a K : MvPowerSeries σ A) ^ p := fun a => by
    change coeToMvPowerSeries.ringHom _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [map_mul, map_pow]
    congr 1
    unfold pMonomial
    rw [map_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    cases x <;> simp
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (fun a ha K => ?_) fun f => ?_
  · have := isPIndependent_mvPowerSeries (σ := σ) h (fun K => (a K : MvPowerSeries σ A)) (by rw [← hco, ha]; simp) K
    exact (coe_injective σ A) (by simpa using this)
  · induction f using MvPolynomial.induction_on' with
    | monomial e c =>
      obtain ⟨b, hb, -⟩ := h c
      refine ⟨fun K => if (fun j => K (Sum.inr j)) = exponentMod e then monomial (exponentDiv p e) (b fun i => K (Sum.inl i)) else 0, ?_⟩
      apply coe_injective σ A
      rw [hco]
      ext e'
      rw [exponent_exponentMod_add_smul_exponentDiv (p := p) e', coeff_exponent_add_smul_sum_pMonomial_mul_pow, coeff_coe, coeff_monomial]
      simp only [coeff_coe]
      have hs : ∀ I : ι → Fin p, (fun j => Sum.elim I (exponentMod (p := p) e') (Sum.inr j)) = fun j => exponentMod (p := p) e' j := fun _ => rfl
      have hs' : ∀ I : ι → Fin p, (fun j => Sum.elim I (exponentMod (p := p) e') (Sum.inl j)) = I := fun _ => rfl
      by_cases h1 : e = exponent (exponentMod (p := p) e') + p • exponentDiv p e'
      · have h2 : exponentMod (p := p) e' = exponentMod e := by rw [h1, exponentMod_exponent_add_smul]
        have h3 : exponentDiv p e = exponentDiv p e' := by rw [h1, exponentDiv_exponent_add_smul]
        rw [if_pos h1]
        rw [hb]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [if_pos ((hs I).trans h2), coeff_monomial, if_pos h3]; rfl
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun I _ => ?_
        by_cases h2 : (fun j => exponentMod (p := p) e' j) = exponentMod e
        · rw [if_pos ((hs I).trans h2), coeff_monomial, if_neg, zero_pow hp.out.ne_zero, mul_zero]
          intro h3
          apply h1
          rw [show exponentMod (p := p) e' = exponentMod e from h2, ← h3]; exact exponent_exponentMod_add_smul_exponentDiv e
        · rw [if_neg (fun h => h2 ((hs I).symm.trans h)), MvPolynomial.coeff_zero_apply, zero_pow hp.out.ne_zero, mul_zero]
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      refine ⟨a + b, ?_⟩
      rw [ha, hb, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ => by rw [Pi.add_apply, add_pow_char, mul_add]
end

end Desingularization.LogResolution.JacobianResolution.JacobianCriterion
