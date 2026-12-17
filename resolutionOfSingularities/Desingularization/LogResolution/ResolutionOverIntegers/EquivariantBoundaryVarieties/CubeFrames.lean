import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def mapToExtensionField (A : Subalgebra k K) : Subalgebra k K' := A.map (IsScalarTower.toAlgHom k K K')

def comapBase (R' : Subalgebra k K') : Subalgebra k K := R'.comap (IsScalarTower.toAlgHom k K K')

def adjoinElement (A : Subalgebra k K) (v : K') : Subalgebra k K' := Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {v})

def productAffineLine (X : PointSpace k K) (v : K') : PointSpace k K' :=
  {R' | ∃ A, IsNormalAffineChart A ∧ spec A ⊆ X ∧ R' ∈ spec (adjoinElement A v)}

def pullToExtension (X : PointSpace k K) (J : IdealSheaf k K) : IdealSheaf k K' := fun R' =>
  spanIn R' ((algebraMap K K') '' {f | ∃ R ∈ X, Dominates (comapBase R') R ∧ f ∈ J R})

def cubeIdeal (X : PointSpace k K) (π : IdealSheaf k K) (c₀ : ℕ) (μ : K') : IdealSheaf k K' := fun R' =>
  spanIn R' ({μ} ∪ pullToExtension X (idealPow π c₀) R')

def cube (X : PointSpace k K) (π : IdealSheaf k K) (c₀ : ℕ) (μ : K') : PointSpace k K' :=
  {R' | R' ∈ normalizedBlowup (productAffineLine X μ) (cubeIdeal X π c₀ μ) ∧ pullToExtension X (idealPow π c₀) R' ⊆ spanIn R' {μ}}

def LocalSeminorm.RestrictsTo (w' : LocalSeminorm k K') (w : LocalSeminorm k K) : Prop := w.R = comapBase w'.R ∧ ∀ f : K, w.v f = w'.v (algebraMap K K' f)

def radiusTorsorChart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') : Subalgebra k K' :=
  normalization (Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
    {algebraMap K K' (m₂ / m₁) * T ^ r, (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹}))

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
