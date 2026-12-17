import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.CoefficientSubmodules
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MonomialClosedness
universe u

section

open MvPolynomial

variable {A : Type u} [CommRing A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (P : Submodule A (MvPolynomial (Fin r) A)) : Prop :=
  ∀ g ∈ P, ∀ a, monomial a (g.coeff a) ∈ P

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_one : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (1 : Submodule A (MvPolynomial (Fin r) A)) := by
  intro g hg a
  rw [Submodule.mem_one] at hg ⊢
  refine hg.elim fun c hc => ?_
  subst hc
  rw [MvPolynomial.algebraMap_eq, coeff_C]
  split_ifs with h
  · subst h; exact ⟨c, rfl⟩
  · exact ⟨0, by simp⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul {P P' : Submodule A (MvPolynomial (Fin r) A)} (hP : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed P) (hP' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed P') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (P * P') := by
  intro g hg
  refine Submodule.mul_induction_on hg (fun g₁ h₁ g₂ h₂ a => ?_) (fun x y hx hy a => ?_)
  · rw [coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, ← monomial_mul]
    exact Submodule.mul_mem_mul (hP _ h₁ _) (hP' _ h₂ _)
  · rw [MvPolynomial.coeff_add_apply, (monomial a).map_add]; exact Submodule.add_mem _ (hx a) (hy a)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_pow {P : Submodule A (MvPolynomial (Fin r) A)} (hP : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed P) : ∀ n : ℕ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (P ^ n)
  | 0 => by rw [pow_zero]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_one
  | n + 1 => by rw [pow_succ]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (isMonomialClosed_pow hP n) hP

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials (A : Type u) [CommRing A] (r : ℕ) : Type u := MvPolynomial (Fin r) A
abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials (A : Type u) [CommRing A] (r : ℕ) : Type u := AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (ℕ × ℕ)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r →+* MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) :=
  eval₂Hom ((C : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r →+* _).comp ((algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r)).comp C))
    (fun D => X D * C (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) (X D)))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial_monomial (b : Fin r →₀ ℕ) (c : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial (monomial b c) = monomial b (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) (monomial b c)) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial, coe_eval₂Hom, eval₂_monomial]
  simp only [mul_pow, Finsupp.prod_mul]
  rw [monomial_eq (s := b) (a := algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) (monomial b c)), monomial_eq (s := b) (a := c)]
  have h1 : (b.prod fun n e => (C (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) (X n)) : MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r)) ^ e) =
      C (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) (b.prod fun n e => (X n : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) ^ e)) := by
    rw [map_finsuppProd, map_finsuppProd]; simp only [map_pow]
  rw [h1, map_mul, map_mul, RingHom.comp_apply, RingHom.comp_apply]
  ring

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r →+* MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) :=
  AddMonoidAlgebra.liftNCRingHom _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial
    ((C : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r →+* MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r)).toMonoidHom.comp (AddMonoidAlgebra.of (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) (ℕ × ℕ)))
    (fun _ _ => Commute.all _ _)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_single (ν : ℕ × ℕ) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (AddMonoidAlgebra.single ν g) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial g * C (AddMonoidAlgebra.single ν 1) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion, AddMonoidAlgebra.liftNCRingHom]
  exact AddMonoidAlgebra.liftNC_single _ _ _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_single_monomial (ν : ℕ × ℕ) (b : Fin r →₀ ℕ) (c : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (AddMonoidAlgebra.single ν (monomial b c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r)) =
      monomial b (AddMonoidAlgebra.single ν (monomial b c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r)) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_single, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansionOfPolynomial_monomial, mul_comm, C_mul_monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion (a : Fin r →₀ ℕ) (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) (ν : ℕ × ℕ) :
    (coeff a (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion z)).coeff ν = monomial a (coeff a (z.coeff ν)) := by
  classical
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [RingHom.map_add, MvPolynomial.coeff_add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_add_apply, (monomial a).map_add]
  | single μ g =>
    induction g using MvPolynomial.induction_on' with
    | monomial b c =>
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_single_monomial, coeff_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hb : b = a
      · subst hb
        rw [if_pos rfl, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> simp
      · rw [if_neg hb, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs <;> simp [coeff_monomial, hb]
    | add p q hp hq =>
      rw [AddMonoidAlgebra.single_add, RingHom.map_add, MvPolynomial.coeff_add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_add_apply, (monomial a).map_add]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion_single (a : Fin r →₀ ℕ) (ν : ℕ × ℕ) (F : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) :
    coeff a (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (AddMonoidAlgebra.single ν F)) = AddMonoidAlgebra.single ν (monomial a (coeff a F)) := by
  classical
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ => ?_)
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

section

variable (N' : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_coefficientSubmodule (hN : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed N') (ν : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule N' N' ν) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_pow hN _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_pow hN _)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion_mem (hN : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed N') (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') (a : Fin r →₀ ℕ) :
    coeff a (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r)) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N' := fun ν => by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_coefficientSubmodule N' hN ν _ (z.2 ν) a

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range (hN : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed N') (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) ∈ Set.range (MvPolynomial.map (σ := Fin r) (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r))) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  rw [Finset.mem_coe, mem_coeffs_iff] at hc
  refine hc.elim fun n hn => ?_
  rw [hn.2]
  exact ⟨⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion_mem N' hN z n⟩, rfl⟩

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_bigradedReesAlgebra_injective : Function.Injective
    (MvPolynomial.map (σ := Fin r) (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r))) :=
  map_injective _ Subtype.val_injective

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.reesMonomialExpansion (hN : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed N') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N' →+* MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') where
  toFun z := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN z).choose
  map_one' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_bigradedReesAlgebra_injective N' (by
    rw [(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN 1).choose_spec, map_one, OneMemClass.coe_one, map_one])
  map_mul' z w := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_bigradedReesAlgebra_injective N' (by
    rw [(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN (z * w)).choose_spec, map_mul, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN z).choose_spec,
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN w).choose_spec, MulMemClass.coe_mul, map_mul])
  map_zero' := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_bigradedReesAlgebra_injective N' (by
    rw [(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN 0).choose_spec, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' z w := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_bigradedReesAlgebra_injective N' (by
    rw [(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN (z + w)).choose_spec, RingHom.map_add, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN z).choose_spec,
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN w).choose_spec, AddMemClass.coe_add, RingHom.map_add])

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_reesMonomialExpansion (hN : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed N') (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') :
    MvPolynomial.map (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.reesMonomialExpansion N' hN z) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.BigradedPolynomials A r) :=
  (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion_mem_range N' hN z).choose_spec

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.integralOverPowers_monomial_of_isMonomialClosed (hN : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed N') {F : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r} (hF : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N' F) (a : Fin r →₀ ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N' (monomial a (coeff a F)) := by
  have hc : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule N' N' (1, 0) = N' := by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.coefficientSubmodule]
  have h1 : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N') (AddMonoidAlgebra.single (1, 0) F) :=
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.integralOverPowers_coefficientSubmodule_iff.mp (by rw [hc]; exact hF)
  have h2 : IsIntegral (MvPolynomial (Fin r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.bigradedReesAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.Polynomials A r) N' N')) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (AddMonoidAlgebra.single (1, 0) F)) :=
    IsIntegral.map_of_comp_eq (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.reesMonomialExpansion N' hN) _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.monomialExpansion (RingHom.ext fun z => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_reesMonomialExpansion N' hN z) h1
  have h3 := MvPolynomial.isIntegral_iff_isIntegral_coeff.mp h2 a
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.coeff_monomialExpansion_single] at h3
  have h4 := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.CoefficientModules.integralOverPowers_of_isIntegral_single h3
  rw [hc] at h4
  exact h4

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MonomialClosedness
