import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable (k : Type u) [CommRing k] {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (c : ℕ)

noncomputable def appendZeroPolyHom : ToricPolynomialRing k Q c →+* ToricPolynomialRing k Q' c :=
  MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom k (appendZeroSubmonoidHom hQ))

end

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (t : Fin l → K'ˣ)

def appendUnits (e : Fin r → Kˣ) (t : Fin l → K'ˣ) : Fin (r + l) → K'ˣ :=
  Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (e i)) t

attribute [local simp] appendUnits

def baseChangeChartRing : Type u :=
  @TensorProduct (ToricPolynomialRing k Q T.c) _ (ToricPolynomialRing k Q' T.c) T.S _ _ (appendZeroPolyHom k hQ T.c).toAlgebra.toModule _

noncomputable def baseChangeChartRingCommRing : CommRing (baseChangeChartRing T hQ) :=
  letI := (appendZeroPolyHom k hQ T.c).toAlgebra
  Algebra.TensorProduct.instCommRing

noncomputable instance instCommRingBaseChangeChartRing : CommRing (baseChangeChartRing T hQ) := baseChangeChartRingCommRing T hQ

noncomputable def baseChangeChartRingAlgebra : Algebra (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ) :=
  letI := (appendZeroPolyHom k hQ T.c).toAlgebra
  Algebra.TensorProduct.leftAlgebra

noncomputable instance instAlgebraToricPolynomialRingBaseChangeChartRing : Algebra (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ) := baseChangeChartRingAlgebra T hQ

instance instEtaleToricPolynomialRingBaseChangeChartRing : Algebra.Etale (ToricPolynomialRing k Q' T.c) (baseChangeChartRing T hQ) := by
  letI := (appendZeroPolyHom k hQ T.c).toAlgebra
  exact Algebra.Etale.baseChange (ToricPolynomialRing k Q T.c) T.S (ToricPolynomialRing k Q' T.c)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
