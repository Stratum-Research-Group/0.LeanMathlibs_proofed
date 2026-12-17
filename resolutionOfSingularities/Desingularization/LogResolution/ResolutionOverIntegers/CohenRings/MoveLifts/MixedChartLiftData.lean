import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.UnramifiedRigidityModT
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

abbrev IntegralCoordinateRing (_k : Type u) (r M : ℕ) := MvPolynomial (Fin r ⊕ Fin M) (ULift.{u} ℤ)

structure MixedChartLiftData {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  r : ℕ
  X : Fin r → K
  T : K
  r₀ : ℕ
  M : ℕ
  E : ℕ
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  θA : ι → Fin M → K
  θB : ι → Fin M → K
  ω : ι → Fin E → K
  chart : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (A i) ∧ spec (A i) ⊆ F.X
  cover : ∀ R ∈ F.X, ∃ i, R ∈ spec (A i)
  sep : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis k (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasis k (⟨M, E, X, θB i, ω i⟩ : MixedCoordinates K r)
  etale : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (A i) (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsIsPBasisOfChart (A i) (⟨M, E, X, θB i, ω i⟩ : MixedCoordinates K r)
  T_mem : ∀ i, T ∈ A i
  T_ne : T ≠ 0
  T_X : T ∈ Subfield.closure (Set.range X)
  r₀_pos : 0 < r₀
  π_eq : ∀ R ∈ F.X, T ^ r₀ ∈ F.π R ∧ F.π R ⊆ spanIn R {T ^ r₀}
  hom : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous F.G (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordsHomogeneous F.G (⟨M, E, X, θB i, ω i⟩ : MixedCoordinates K r)
  T_hom : ∃ l, T ∈ F.G.pc l
  X_wt : ∃ (w : Fin r → Fin j → ℤ) (s : Fin r → Fin j), (∀ i, X i ∈ F.G.pc (w i)) ∧
    ∀ i i', w i (s i') = if i = i' then 1 else 0
  X_unit : ∀ R ∈ F.X, IsUnitIn R T → ∀ i, IsUnitIn R (X i)
  Esh : ι → Type u
  instCommRingResidueModel : ∀ i, CommRing (Esh i)
  instAlgebraIntegralCoordinateRingResidueModel : ∀ i, Algebra (IntegralCoordinateRing k r M) (Esh i)
  instAlgebraResidueModel : ∀ i, Algebra k (Esh i)
  ft : ∀ i, Algebra.FiniteType k (Esh i)
  unr : ∀ i, Algebra.FormallyUnramified (IntegralCoordinateRing k r M) (Esh i)
  s : ∀ i, Esh i →ₐ[k] A i ⧸ Ideal.span {(⟨T, T_mem i⟩ : A i)}
  t : ∀ i, Esh i →ₐ[k] A i ⧸ Ideal.span {(⟨T, T_mem i⟩ : A i)}
  s_X : ∀ i l, ∃ a : A i, (a : K) = X l ∧ s i (algebraMap (IntegralCoordinateRing k r M) (Esh i) (MvPolynomial.X (Sum.inl l))) = Ideal.Quotient.mk _ a
  s_θ : ∀ i m, ∃ a : A i, (a : K) = θA i m ∧ s i (algebraMap (IntegralCoordinateRing k r M) (Esh i) (MvPolynomial.X (Sum.inr m))) = Ideal.Quotient.mk _ a
  t_X : ∀ i l, ∃ a : A i, (a : K) = X l ∧ t i (algebraMap (IntegralCoordinateRing k r M) (Esh i) (MvPolynomial.X (Sum.inl l))) = Ideal.Quotient.mk _ a
  t_θ : ∀ i m, ∃ a : A i, (a : K) = θB i m ∧ t i (algebraMap (IntegralCoordinateRing k r M) (Esh i) (MvPolynomial.X (Sum.inr m))) = Ideal.Quotient.mk _ a
  lcA : ∀ i, IsGeneratedModTUpToUnits (A i) ⟨T, T_mem i⟩ (ω i) (Set.range (s i))
  lcB : ∀ i, IsGeneratedModTUpToUnits (A i) ⟨T, T_mem i⟩ (ω i) (Set.range (t i))
  ovlA : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), ∀ hT : T ∈ R, ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing k r M) E')
    (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
    (∀ q, ∃ a : R, (a : K) = Sum.elim X (θA l) q ∧ σ (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = θA i m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ
  ovlB : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), ∀ hT : T ∈ R, ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing k r M) E')
    (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
    (∀ q, ∃ a : R, (a : K) = Sum.elim X (θB l) q ∧ σ (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = θB i m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ
  addF : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), ∀ hT : T ∈ R, ∀ p : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (⟨M, E, X, θA i, ω i⟩ : MixedCoordinates K r) T p →
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing k r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E')
      (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
      (∀ q, ∃ a : R, (a : K) = Sum.elim X (θB l) q ∧ tl (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : K) = θB l m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : HasCoeffsIn (R : Set K) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e)

attribute [instance] MixedChartLiftData.instCommRingResidueModel MixedChartLiftData.instAlgebraIntegralCoordinateRingResidueModel MixedChartLiftData.instAlgebraResidueModel MixedChartLiftData.ft MixedChartLiftData.unr

def MixedChartLiftData.firstCoords {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} (I : MixedChartLiftData F) (i : I.ι) :
    MixedCoordinates K I.r := ⟨I.M, I.E, I.X, I.θA i, I.ω i⟩

def MixedChartLiftData.secondCoords {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} (I : MixedChartLiftData F) (i : I.ι) :
    MixedCoordinates K I.r := ⟨I.M, I.E, I.X, I.θB i, I.ω i⟩

structure MixedChartLiftData.CompatibilityConditions {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} (I : MixedChartLiftData F) :
    Prop where
  compatA : ∀ i l, ∀ R ∈ spec (I.A i) ∩ spec (I.A l), ∀ p : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (I.firstCoords l) I.T p →
    ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R I.T (p.τ ((I.firstCoords i).θ a)) ((I.firstCoords i).θ a)
  compatB : ∀ i l, ∀ R ∈ spec (I.A i) ∩ spec (I.A l), ∀ p : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (I.secondCoords l) I.T p →
    ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R I.T (p.τ ((I.secondCoords i).θ a)) ((I.secondCoords i).θ a)
  affA : ∀ i (p : LocalPresentation k K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (I.firstCoords i) I.T p → p.IsAdaptedToChart (I.A i)
  affB : ∀ i (p : LocalPresentation k K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (I.secondCoords i) I.T p → p.IsAdaptedToChart (I.A i)
  desc : ∀ i l, ∀ R ∈ spec (I.A i) ∩ spec (I.A l), ∀ p q : LocalPresentation k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (I.firstCoords i) I.T p →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (I.secondCoords l) I.T q →
    ∀ a d, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.CoeffsCongrMod R I.T (q.τ (coeff d (p.τ ((I.secondCoords l).θ a)))) (coeff d (p.τ ((I.secondCoords l).θ a)))

def MixedChartLiftData.toData {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} (I : MixedChartLiftData F)
    (h : I.CompatibilityConditions) : MixedChartData F where
  tor := I.tor
  isTor := I.isTor
  r := I.r
  X := I.X
  T := I.T
  r₀ := I.r₀
  M := I.M
  E := I.E
  ι := I.ι
  fin := I.fin
  A := I.A
  CA := I.firstCoords
  CB := I.secondCoords
  chart := I.chart
  cover := I.cover
  X_eq := fun _ => ⟨rfl, rfl⟩
  dimN := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  sep := I.sep
  etale := I.etale
  T_mem := I.T_mem
  T_ne := I.T_ne
  T_X := I.T_X
  r₀_pos := I.r₀_pos
  π_eq := I.π_eq
  hom := I.hom
  T_hom := I.T_hom
  X_wt := I.X_wt
  X_unit := I.X_unit
  compatA := h.compatA
  compatB := h.compatB
  affA := h.affA
  affB := h.affB
  desc := h.desc

def MixedChartLiftDataCompatible (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (I : MixedChartLiftData F), I.CompatibilityConditions

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
