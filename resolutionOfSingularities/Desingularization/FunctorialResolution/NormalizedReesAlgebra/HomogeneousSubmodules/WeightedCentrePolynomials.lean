import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MonomialClosedness
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.WeightedCentrePolynomials
universe u

section

open MvPolynomial

variable {A : Type u} [CommRing A] {r : ℕ}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_sup {P P' : Submodule A (MvPolynomial (Fin r) A)} (hP : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed P) (hP' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed P') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (P ⊔ P') := by
  intro g hg a
  refine (Submodule.mem_sup.mp hg).elim fun y hy => hy.2.elim fun z hz => ?_
  rw [← hz.2, MvPolynomial.coeff_add_apply, (monomial a).map_add]
  exact Submodule.add_mem_sup (hP _ hy.1 a) (hP' _ hz.1 a)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_monomial (b : Fin r →₀ ℕ) (c : A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (Submodule.span A {(monomial b c : MvPolynomial (Fin r) A)}) := by
  classical
  intro g hg a
  refine (Submodule.mem_span_singleton.mp hg).elim fun t ht => ?_
  rw [← ht, AddMonoidAlgebra.coeff_smul_apply, coeff_monomial]
  split_ifs with h
  · subst h
    rw [(monomial b).map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [smul_zero, map_zero]
    exact Submodule.zero_mem _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal (I : Ideal A) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (Submodule.map (Algebra.linearMap A (MvPolynomial (Fin r) A)) I) := by
  intro g hg a
  refine (Submodule.mem_map.mp hg).elim fun c hc => ?_
  rw [← hc.2, Algebra.linearMap_apply, MvPolynomial.algebraMap_eq, coeff_C]
  split_ifs with h
  · subst h
    exact Submodule.mem_map_of_mem hc.1
  · rw [map_zero]
    exact Submodule.zero_mem _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_prod {ι : Type*} (s : Finset ι) (P : ι → Submodule A (MvPolynomial (Fin r) A))
    (hP : ∀ i ∈ s, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (P i)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (∏ i ∈ s, P i) :=
  Finset.prod_induction _ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (fun _ _ h1 h2 => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul h1 h2) _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_one hP

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal (I : Ideal A) : Submodule A (MvPolynomial (Fin r) A) :=
  Submodule.map (Algebra.linearMap A (MvPolynomial (Fin r) A)) I

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedFactorPolynomial (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) : Submodule A (MvPolynomial (Fin r) A) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal (𝔞 ^ (2 * d)) + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal (𝔞 ^ (2 * d)) * Submodule.span A {X D} +
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal (𝔞 ^ d * 𝔡) * Submodule.span A {X D ^ 3} + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal (𝔡 ^ 2) * Submodule.span A {X D ^ 4}

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Submodule A (MvPolynomial (Fin r) A) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal 𝔠 * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedFactorPolynomial 𝔞 (𝔡 D) d D

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_X_pow (D : Fin r) (k : ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (Submodule.span A {(X D ^ k : MvPolynomial (Fin r) A)}) := by
  rw [X_pow_eq_monomial]
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_monomial _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_weightedCenterPolynomial (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.IsMonomialClosed (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial 𝔠 𝔞 𝔡 d) := by
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_prod _ _ fun D _ => ?_)
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_sup (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_sup (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_sup (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _) ?_))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_X_pow D 3))) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_X_pow D 4))
  have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_span_X_pow (A := A) D 1
  rwa [pow_one] at this

variable (A r) in
noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions : MvPolynomial (Fin r) A →ₐ[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r :=
  IsScalarTower.toAlgHom A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal (I : Ideal A) :
    Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal I) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I := by
  change Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal I) = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal, ← Submodule.map_comp]
  congr 1

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_span_X_pow (D : Fin r) (k : ℕ) :
    Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) (Submodule.span A {(X D ^ k : MvPolynomial (Fin r) A)}) =
      Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ k} := by
  change Submodule.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r).toLinearMap _ = _
  rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply, map_pow]
  rfl

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) :
    Submodule.mapHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.toRationalFunctions A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial 𝔠 𝔞 𝔡 d) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule, map_mul, map_prod, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal]
  congr 1
  refine Finset.prod_congr rfl fun D _ => ?_
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedFactorPolynomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor, map_add, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_span_X_pow]
  have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_span_X_pow (A := A) D 1
  rw [pow_one, pow_one] at this
  rw [this]

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.WeightedCentrePolynomials
