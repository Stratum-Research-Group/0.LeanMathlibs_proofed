import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

structure BoundaryZariskiChart (p : ℕ) (π : IdealSheaf k K) (U : PointSpace k K) where
  n : ℕ
  S : Type u
  [instCommRing : CommRing S]
  C : LogChart n S
  A : Subalgebra k K
  chart : IsNormalAffineChart A
  sub : spec A ⊆ U
  σ : S →+* A
  surj : Function.Surjective σ
  ker : RingHom.ker σ = Ideal.span {C.equation p}
  pi : ∀ R ∈ spec A, π R = spanIn R {((σ (∏ i, C.coord i ^ C.α i) : A) : K)}

attribute [instance] BoundaryZariskiChart.instCommRing

def IsCenterOf (P : UntiltPoint V k K') (R : Subalgebra k K') : Prop :=
  R ≤ P.R ∧ ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f < 1 ↔ ¬ IsUnitIn R f)

noncomputable def untiltIdealNorm (W : PointSpace k K') (J : IdealSheaf k K') (P : UntiltPoint V k K') : ℝ :=
  sSup {t | ∃ R ∈ W, IsCenterOf P R ∧ ∃ f ∈ J R, t = P.seminorm f}

def untiltTube {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (A : PointSpace k K') : Set (UntiltPoint V k K') :=
  {P | P.R ∈ F.X ∧ (1 : K') ∈ F.π P.R ∧ (∃ R ∈ A, IsCenterOf P R) ∧ untiltIdealNorm F.X F.π P < 1}

def boundaryTube {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (A : PointSpace k K') : Set (LocalSeminorm k K') :=
  {w | w ∈ F.tube A ∧ idealNorm F.X F.π w < 1}

def IsChartLift {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) (ι : K →ₐ[k] K') (P : UntiltPoint V k K')
    (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O) : Prop :=
  (∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1) ∧ IsPointLift V c.C j τ₀ ∧
  ∀ s : c.S, ∃ h : ι ((c.σ s : c.A) : K) ∈ P.R,
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)) = P.η ⟨_, h⟩

def InBall {π : IdealSheaf k K} {U : PointSpace k K} (ι : K →ₐ[k] K') (P Q : UntiltPoint V k K') (r : NNReal) (strict : Bool) :
    Prop :=
  ∃ (c : BoundaryZariskiChart p π U) (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O),
    IsChartLift c ι P j τ ∧ IsChartLift c ι Q j' τ' ∧ HasSameCenter V j j' ∧
    (if strict then chartDist V c.C j j' < r else chartDist V c.C j j' ≤ r)

def SameValueAt (P Q : UntiltPoint V k K') (x : K') (hP : x ∈ P.R) (hQ : x ∈ Q.R) : Prop :=
  ∃ a b : WittVector p O, Ideal.Quotient.mk (Ideal.span {P.ξ}) b ≠ 0 ∧ Ideal.Quotient.mk (Ideal.span {Q.ξ}) b ≠ 0 ∧
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ b) * P.η ⟨x, hP⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a) ∧
    algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ b) * Q.η ⟨x, hQ⟩ =
      algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a)

def IsTiltOfValue (P : UntiltPoint V k K') (x : K') (c : O) : Prop :=
  ∃ h : x ∈ P.R, P.η ⟨x, h⟩ =
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))

def HasSameGeometricCenter (P Q : UntiltPoint V k K') (R : Subalgebra k K') : Prop :=
  IsCenterOf P R ∧ IsCenterOf Q R ∧ ∀ f (hP : f ∈ P.R) (hQ : f ∈ Q.R), f ∈ R → ∀ a : WittVector p O,
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a) = P.η ⟨f, hP⟩ →
    untiltFieldNorm V Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a)) < 1

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
