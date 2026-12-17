import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFaceOfLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A A' : Subalgebra k K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P' : Ideal A'}
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))

noncomputable def faceLatticeMap (x : Fin r → ℤ) : Fin dd → ℤ := by
  classical
  exact if h : x ∈ unitFaceOfLocalization A' P' e Q' then κ (toSpan h) else 0

noncomputable abbrev constantMapOfChart : A →+* AddMonoidAlgebra (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P') ⧸
    monomialMaxIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q) (Fin dd → ℤ) :=
  constantMap _ (le_localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P'))

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
