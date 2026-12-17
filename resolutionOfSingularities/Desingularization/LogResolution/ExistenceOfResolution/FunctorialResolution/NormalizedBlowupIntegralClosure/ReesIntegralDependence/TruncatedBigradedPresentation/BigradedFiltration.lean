import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.BigradedFiltration
universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.bigradedSingle {K : Type u} [CommRing K] (ν : ℕ × ℕ) (x : K) : AddMonoidAlgebra K (ℕ × ℕ) :=
  AddMonoidAlgebra.single ν x

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] where
  piece : ℕ × ℕ → Submodule A K
  one_mem : (1 : K) ∈ piece 0
  mul_mem : ∀ (ν ν' : ℕ × ℕ) (x y : K), x ∈ piece ν → y ∈ piece ν' → x * y ∈ piece (ν + ν')
  fl : ∀ n n' : ℕ, piece (n, n' + 1) ≤ piece (n + 1, n')
  secondIdeal : Ideal A

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration A K)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration.monomialSubalgebra : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) :=
  Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.bigradedSingle ν x}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration.monomial_mem_monomialSubalgebra {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.bigradedSingle ν x ∈ Q.monomialSubalgebra :=
  Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration.monomialElem {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : Q.monomialSubalgebra := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.bigradedSingle ν x, Q.monomial_mem_monomialSubalgebra hx⟩

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.BigradedFiltration.MixedChartPoint (Λ : Type u) [CommRing Λ] where
  ev : Q.monomialSubalgebra →+* Λ
  good : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    IsUnit (ev (Q.monomialElem h₁) * ev (Q.monomialElem h₂))

end

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation (R : Type u) [CommRing R] where
  rank : ℕ
  degree : Fin rank → ℕ × ℕ
  degreeBound : ℕ
  deg_le : ∀ i, (degree i).1 + (degree i).2 ≤ degreeBound
  structureConst : Fin rank → Fin rank → Fin rank → R
  c_deg : ∀ i j l, structureConst i j l ≠ 0 → degree l = degree i + degree j
  unitCoeff : Fin rank → R
  unit_deg : ∀ l, unitCoeff l ≠ 0 → degree l = 0
  shiftMatrix : Fin rank → Fin rank → R
  flm_deg : ∀ i l, shiftMatrix i l ≠ 0 → ∃ n n', degree i = (n, n' + 1) ∧ degree l = (n + 1, n')
  flm_c : ∀ i j, (∃ n n', degree i = (n, n' + 1)) → (degree i + degree j).1 + (degree i + degree j).2 ≤ degreeBound → ∀ s,
    ∑ l, shiftMatrix i l * structureConst l j s = ∑ l, structureConst i j l * shiftMatrix l s

section

variable {R : Type u} [CommRing R] (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation R)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.InDegreeRange (i j : Fin J.rank) : Prop := (J.degree i + J.degree j).1 + (J.degree i + J.degree j).2 ≤ J.degreeBound

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.Realization (Λ : Type u) [CommRing Λ] (σ : R →+* Λ) where
  lam : Fin J.rank → Λ
  unit_eq : ∑ l, σ (J.unitCoeff l) * lam l = 1
  mul_eq : ∀ i j, J.InDegreeRange i j → lam i * lam j = ∑ l, σ (J.structureConst i j l) * lam l
  good : ∃ i j, (∃ n, J.degree i = (n + 1, 0)) ∧ (∃ n', J.degree j = (0, n' + 1)) ∧ IsUnit (lam i * lam j)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.BasisChange (Λ : Type u) [CommRing Λ] where
  σ : R →+* Λ
  σ₁ : R →+* Λ
  g : Matrix (Fin J.rank) (Fin J.rank) Λ
  g_unit : IsUnit g
  g_deg : ∀ s l, g s l ≠ 0 → J.degree s = J.degree l
  g_one : ∀ s, ∑ l, g s l * σ (J.unitCoeff l) = σ₁ (J.unitCoeff s)
  g_mul : ∀ i j, J.InDegreeRange i j → ∀ s,
    ∑ l, g s l * σ (J.structureConst i j l) = ∑ a, ∑ b, g a i * g b j * σ₁ (J.structureConst a b s)
  g_fl : ∀ i s, ∑ l, g s l * σ (J.shiftMatrix i l) = ∑ a, g a i * σ₁ (J.shiftMatrix a s)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.TruncatedBigradedPresentation.BigradedFiltration
