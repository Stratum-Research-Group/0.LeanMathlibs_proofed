import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable def quotientLift {A : Type u} [CommRing A] (I : Ideal A) : A ⧸ I → A :=
  Function.surjInv Ideal.Quotient.mk_surjective

lemma pow_mem_frobeniusPowerSubalgebra (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (q : ℕ) (x : A) :
    (Ideal.Quotient.mk IS x) ^ q ∈ powerSubalgebra k IS q := by
  unfold powerSubalgebra
  exact Algebra.subset_adjoin ⟨Ideal.Quotient.mk IS x, rfl⟩

def ReesPointUniqueExceptionalValue : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (Λ : Type u) [CommRing Λ]
    (P : Q.FibrePoint Λ), ∃! t : Λ, P.HasParameter t

def ExistsFrobeniusTruncation : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Type u) [CommRing A] [Algebra k A] (IS : Ideal A) (e m : ℕ), IS.IsRadical → m ≤ p ^ e →
    ∃ κ : powerSubalgebra k IS (p ^ e) →ₐ[k] A ⧸ IS ^ m,
      ∀ x : A, κ ⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))

def _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.IsPresentedInDegree {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (n₁ : ℕ) : Prop :=
  Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} = Q.bigradedAlgebra ∧
  ∀ (Λ : Type u) [CommRing Λ] (f : ∀ ν : ℕ × ℕ, Q.piece ν →+ Λ),
    f 0 ⟨1, Q.one_mem_piece⟩ = 1 →
    (∀ (ν ν' : ℕ × ℕ) (x : Q.piece ν) (y : Q.piece ν'), (ν + ν').1 + (ν + ν').2 ≤ n₁ →
      f (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y x.2 y.2⟩ = f ν x * f ν' y) →
    ∃! F : Q.bigradedAlgebra →+* Λ, ∀ (ν : ℕ × ℕ) (x : Q.piece ν), ν.1 + ν.2 ≤ n₁ → F (Q.generator x.2) = f ν x

def ReesAlgebraEventuallyPresented : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsNoetherianRing A] (Q : BigradedData A K),
    Q.bigradedAlgebra.FG → ∃ n₀ : ℕ, ∀ n₁, n₀ ≤ n₁ → Q.IsPresentedInDegree n₁

def _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.IsJetBasis {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra k A] (Q : BigradedData A K) (q m : ℕ) (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m)
    (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K) : Prop :=
  (∀ i, w i ∈ Q.piece (J.degree i)) ∧
  (∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ J.degreeBound → ∀ x ∈ Q.piece ν, ∃! c : {i // J.degree i = ν} → powerSubalgebra k Q.baseIdeal q,
      x - ∑ i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (c i)) • w i.1 ∈ Q.baseIdeal ^ m • Q.piece ν) ∧
  (∀ i j, J.DegreesInRange i j →
      w i * w j - ∑ l : {l // J.degree l = J.degree i + J.degree j}, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (J.mulCoeff i j l)) • w l.1 ∈
        Q.baseIdeal ^ m • Q.piece (J.degree i + J.degree j)) ∧
  (1 - ∑ l : {l // J.degree l = 0}, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (J.unitCoeff l)) • w l.1 ∈ Q.baseIdeal ^ m • Q.piece 0) ∧
  (∀ i n n', J.degree i = (n, n' + 1) →
      w i - ∑ l : {l // J.degree l = (n + 1, n')}, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ (J.levelMap i l)) • w l.1 ∈ Q.baseIdeal ^ m • Q.piece (n + 1, n'))

def FiniteLevelPointsEquivJetHoms : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) (q m : ℕ) (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal q))
    (w : Fin J.rank → K) (hJ : Q.IsJetBasis q m κ J w), Q.IsPresentedInDegree J.degreeBound →
    ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ),
      ∃ e : {P : Q.FibrePoint Λ // P.LiesOnLevel m ∧ ∀ c, P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c} ≃
          J.AlgebraPoint Λ σ,
        ∀ P i, (e P).coords i = P.1.eval (Q.generator (hJ.1 i))

def JetFrameTransitionUnique : Prop :=
  ∀ (R : Type u) [CommRing R] (J : JetPresentation R) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (ε : J.BasisChange Λ)
    (lam : J.AlgebraPoint Λ ε.source), ∃! lam' : J.AlgebraPoint Λ ε.target, ∀ l, lam.coords l = ∑ s, ε.matrix s l * lam'.coords s

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
