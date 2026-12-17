module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

public section

namespace MvPolynomial

theorem coeff_zero_apply {σ R : Type*} [CommSemiring R] (d : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff d = 0 := rfl

theorem coeff_add_apply {σ R : Type*} [CommSemiring R] (d : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    (p + q).coeff d = p.coeff d + q.coeff d := by simp

end MvPolynomial

end

public meta section

-- Expand the original notation to mathlib's coefficient projection so rewrite lemmas match it.
macro:max "Polynomial.coeff" : term => `(AddMonoidAlgebra.coeff)

macro:max "MvPolynomial.coeff" d:term:arg p:term:arg : term =>
  `(AddMonoidAlgebra.coeff ($p : MvPolynomial _ _) $d)

macro:max "MvPolynomial.coeff" d:term:arg : term =>
  `(fun p : MvPolynomial _ _ ↦ AddMonoidAlgebra.coeff p $d)

namespace MvPolynomial

scoped macro:max "coeff" d:term:arg p:term:arg : term => `(MvPolynomial.coeff $d $p)

scoped macro:max "coeff" d:term:arg : term => `(MvPolynomial.coeff $d)

end MvPolynomial

end
