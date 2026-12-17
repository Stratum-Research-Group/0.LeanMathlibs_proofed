import Mathlib
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

def IsSeparableOver (R D : Type u) [CommRing R] [IsDomain R] [CommRing D] [Algebra R D] : Prop :=
  Function.Injective (algebraMap R D) ∧
    ∀ (K' : Type u) [Field K'] [Algebra (FractionRing R) K'] [FiniteDimensional (FractionRing R) K'],
      letI : Algebra R K' :=
        ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
      IsReduced (D ⊗[R] K')

def IsSeparableHom {R D : Type u} [CommRing R] [IsDomain R] [CommRing D] (φ : R →+* D) : Prop :=
  letI := φ.toAlgebra
  IsSeparableOver R D

section

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (r : ℕ)

noncomputable def genericMatrixPolynomial : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

abbrev FrameGroupoidRing : Type u := Localization.Away (genericMatrixPolynomial k R r).det

noncomputable def sourceMap : R →+* FrameGroupoidRing k R r :=
  (algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)).comp
    (MvPolynomial.C.comp Algebra.TensorProduct.includeLeftRingHom)

noncomputable def targetMap : R →+* FrameGroupoidRing k R r :=
  (algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)).comp
    (MvPolynomial.C.comp (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom)

noncomputable def genericMatrix : Matrix (Fin r) (Fin r) (FrameGroupoidRing k R r) :=
  (genericMatrixPolynomial k R r).map (algebraMap _ (FrameGroupoidRing k R r))

variable {k R r}

noncomputable def pointSource {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) : R →+* D := x.comp (sourceMap k R r)

noncomputable def pointTarget {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) : R →+* D := x.comp (targetMap k R r)

noncomputable def pointMatrix {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) : Matrix (Fin r) (Fin r) D :=
  (genericMatrix k R r).map x

def IsPointOf {D : Type u} [CommRing D] (I : Ideal (FrameGroupoidRing k R r)) (x : FrameGroupoidRing k R r →+* D) : Prop :=
  I ≤ RingHom.ker x

variable (k R r)

def IsSubgroupoidAway (f : R) (I : Ideal (FrameGroupoidRing k R r)) : Prop :=
  (∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R r →+* D), IsUnit (pointSource x f) →
      pointSource x = pointTarget x → pointMatrix x = 1 → IsPointOf I x) ∧
  (∀ (D : Type u) [CommRing D] (x y z : FrameGroupoidRing k R r →+* D),
      IsUnit (pointSource x f) → IsUnit (pointTarget x f) → IsUnit (pointTarget y f) →
      pointTarget x = pointSource y → pointSource z = pointSource x → pointTarget z = pointTarget y → pointMatrix z = pointMatrix y * pointMatrix x →
      IsPointOf I x → IsPointOf I y → IsPointOf I z) ∧
  (∀ (D : Type u) [CommRing D] (x z : FrameGroupoidRing k R r →+* D),
      IsUnit (pointSource x f) → IsUnit (pointTarget x f) →
      pointSource z = pointTarget x → pointTarget z = pointSource x → pointMatrix z * pointMatrix x = 1 → IsPointOf I x → IsPointOf I z)

def ContainsWeightedTorus (e : Fin r → ℕ) (I : Ideal (FrameGroupoidRing k R r)) : Prop :=
  ∀ (D : Type u) [CommRing D] (u : Dˣ) (x : FrameGroupoidRing k R r →+* D),
    pointSource x = pointTarget x → pointMatrix x = Matrix.diagonal (fun i => (u : D) ^ e i) → IsPointOf I x

variable [IsDomain R]

def separableComponents (I : Ideal (FrameGroupoidRing k R r)) : Set (Ideal (FrameGroupoidRing k R r)) :=
  {P | P.IsPrime ∧ I ≤ P ∧ IsSeparableHom ((Ideal.Quotient.mk P).comp (sourceMap k R r)) ∧
    IsSeparableHom ((Ideal.Quotient.mk P).comp (targetMap k R r))}

def separablePart (I : Ideal (FrameGroupoidRing k R r)) : Ideal (FrameGroupoidRing k R r) := sInf (separableComponents k R r I)

abbrev SeparablePartAway (I : Ideal (FrameGroupoidRing k R r)) (f : R) : Type u :=
  Localization.Away (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))

noncomputable def sourceAway (I : Ideal (FrameGroupoidRing k R r)) (f : R) : R →+* SeparablePartAway k R r I f :=
  (algebraMap _ (SeparablePartAway k R r I f)).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp (sourceMap k R r))

noncomputable def targetAway (I : Ideal (FrameGroupoidRing k R r)) (f : R) : R →+* SeparablePartAway k R r I f :=
  (algebraMap _ (SeparablePartAway k R r I f)).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp (targetMap k R r))

end

def GenericSmoothnessOfSubgroupoids : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (r : ℕ)
    (e : Fin r → ℕ) (I : Ideal (FrameGroupoidRing k R r)),
    IsSubgroupoidAway k R r 1 I → ContainsWeightedTorus k R r e I →
    ∃ f : R, f ≠ 0 ∧ (sourceAway k R r I f).Smooth ∧ (targetAway k R r I f).Smooth ∧
      IsSubgroupoidAway k R r f (separablePart k R r I) ∧ ContainsWeightedTorus k R r e (separablePart k R r I)

def SeparablePointsCriterion : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (I : Ideal (FrameGroupoidRing k R r))
    (D : Type u) [CommRing D] [IsReduced D] [IsNoetherianRing D] (x : FrameGroupoidRing k R r →+* D),
    IsPointOf I x →
    (∀ Q ∈ minimalPrimes D, IsSeparableHom ((Ideal.Quotient.mk Q).comp (pointSource x)) ∧
      IsSeparableHom ((Ideal.Quotient.mk Q).comp (pointTarget x))) →
    IsPointOf (separablePart k R r I) x

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
