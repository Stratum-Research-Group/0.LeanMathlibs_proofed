import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ChartFreeNearness
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

structure ZariskiChart (p : ℕ) (π : IdealSheaf Λ K) (U : PointSpace Λ K) where
  n : ℕ
  S : Type u
  [instCommRing : CommRing S]
  C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S
  A : Subalgebra Λ K
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A
  sub : spec A ⊆ U
  xA : Fin n → A
  fch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine C A (Ideal.span {∏ i, xA i ^ C.α i})
  hx : ∀ i, fch.ι (xA i) = Ideal.Quotient.mk _ (C.coord i)
  pi : ∀ R ∈ spec A, π R = spanIn R {(((∏ i, xA i ^ C.α i : A)) : K)}

attribute [instance] ZariskiChart.instCommRing

def IsCenter (P : UntiltPoint V Λ K' t) (R : Subalgebra Λ K') : Prop :=
  R ≤ P.R ∧ ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f < 1 ↔ ¬ IsUnitIn R f)

noncomputable def untiltIdealNorm (W : PointSpace Λ K') (J : IdealSheaf Λ K') (P : UntiltPoint V Λ K' t) : ℝ :=
  sSup {r | ∃ R ∈ W, IsCenter P R ∧ ∃ f ∈ J R, r = P.seminorm f}

def untiltTube {j : ℕ} (F : EquivariantBoundaryVariety Λ K' j) (A : PointSpace Λ K') : Set (UntiltPoint V Λ K' t) :=
  {P | P.R ∈ F.X ∧ (1 : K') ∈ F.π P.R ∧ (∃ R ∈ A, IsCenter P R) ∧ untiltIdealNorm F.X F.π P < 1}

def IsChartLift {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (P : UntiltPoint V Λ K' t)
    (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O) : Prop :=
  (∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j τ₀ ∧
  ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → ∃ h : ι (a : K) ∈ P.R,
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)) = P.η ⟨_, h⟩

def InBall {π : IdealSheaf Λ K} {U : PointSpace Λ K} (ι : K →ₐ[Λ] K') (P Q : UntiltPoint V Λ K' t) (r : NNReal) (strict : Bool) :
    Prop :=
  ∃ (c : ZariskiChart p π U) (j j' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O),
    IsChartLift c ι P j τ ∧ IsChartLift c ι Q j' τ' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' ∧
    (if strict then Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < r else Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' ≤ r)

def SameValueAt (P Q : UntiltPoint V Λ K' t) (x : K') (hP : x ∈ P.R) (hQ : x ∈ Q.R) : Prop :=
  ∃ a b : WittVector p O, Ideal.Quotient.mk (Ideal.span {P.ξ}) b ≠ 0 ∧ Ideal.Quotient.mk (Ideal.span {Q.ξ}) b ≠ 0 ∧
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ b) * P.η ⟨x, hP⟩ =
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a) ∧
    algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ b) * Q.η ⟨x, hQ⟩ =
      algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a)

def IsTiltAt (P : UntiltPoint V Λ K' t) (x : K') (c : O) : Prop :=
  ∃ h : x ∈ P.R, P.η ⟨x, h⟩ =
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))

def HasSameGeometricCenter (P Q : UntiltPoint V Λ K' t) (R : Subalgebra Λ K') : Prop :=
  IsCenter P R ∧ IsCenter Q R ∧ ∀ f (hP : f ∈ P.R) (hQ : f ∈ Q.R), f ∈ R → ∀ a : WittVector p O,
    algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ a) = P.η ⟨f, hP⟩ →
    untiltFieldNorm V Q.ξ (Q.η ⟨f, hQ⟩ - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ a)) < 1

def NearAt (π : IdealSheaf Λ K') (R : Subalgebra Λ K') (P Q : UntiltPoint V Λ K' t) : Prop :=
  ∃ (ηP : R →+* UntiltRing V P.ξ) (ηQ : R →+* UntiltRing V Q.ξ),
    (∀ (x : R) (h : (x : K') ∈ P.R), algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (ηP x) = P.η ⟨x, h⟩) ∧
    (∀ (x : R) (h : (x : K') ∈ Q.R), algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (ηQ x) = Q.η ⟨x, h⟩) ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsChartFreeNear V (Ideal.span {x : R | (x : K') ∈ π R}) P.ξ ηP Q.ξ ηQ

def InIntrinsicUnitBall (π : IdealSheaf Λ K') (R : Subalgebra Λ K') (P Q : UntiltPoint V Λ K' t) : Prop :=
  HasSameGeometricCenter P Q R ∧ NearAt π R P Q ∧ ∀ m ∈ boundaryMonoid π R, ∀ (hP : m ∈ P.R) (hQ : m ∈ Q.R), ∃ c : O, c ≠ 0 ∧
    untiltFieldNorm V P.ξ (P.η ⟨m, hP⟩ - algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c ∧
    untiltFieldNorm V Q.ξ (Q.η ⟨m, hQ⟩ - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
