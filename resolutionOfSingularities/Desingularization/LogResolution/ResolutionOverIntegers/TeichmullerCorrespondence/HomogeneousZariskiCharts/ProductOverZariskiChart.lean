import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalProductDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoherentTiltPairs
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsProductOverZariskiChart {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (FGh : TorusGrading Λ Kh (jj + r))
    (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (D : FormallyEtaleDoubleChart (p := p) Λ Kh kb Kb)
    (zc : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) F.X) : Prop :=
  ∃ (I : Finset (Fin r)) (J : Finset (Fin zc.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (e : ℕ)
    (lam : Fin r → D.R) (phi : Fin e → D.R) (h₀ : Kh),
    J ⊆ zc.C.xs ∧
    (∀ l ∈ zc.C.xs, l ∉ J → ∃ u : D.R, IsUnit u ∧ (u : Kh) = ι (chartCoordValue zc l)) ∧
    (∀ i (hi : i ∈ I), IsUnit (lam i) ∧ ι (chartCoordValue zc (μ ⟨i, hi⟩).1) = X i / ((lam i : D.R) : Kh) ∧
      ∃ l, chartCoordValue zc (μ ⟨i, hi⟩).1 ∈ F.G.pc l ∧ ((lam i : D.R) : Kh) ∈ FGh.pc (torusWeight jj r i - extendWeight jj r l)) ∧
    (∀ i ∉ I, ∃ x : D.R, (x : Kh) = X i ∧ IsUnit x) ∧
    (∀ l ∉ J, ι (chartCoordValue zc l) ∈ D.R) ∧
    (∀ k, ∃ g, ((phi k : D.R) : Kh) ∈ FGh.pc g) ∧
    (∀ P : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) K,
      MvPolynomial.eval₂ ι.toRingHom (Sum.elim (fun i => ((lam i.1 : D.R) : Kh))
        (Sum.elim (fun i => X i.1) (fun k => ((phi k : D.R) : Kh)))) P = 0 → P = 0) ∧
    (∃ σ : Fin D.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ J} ⊕ {i : Fin r // i ∈ I} ⊕ Fin e,
      ∀ l, ∃ x : D.R, D.ι x = Ideal.Quotient.mk _ (D.C.coord l) ∧
        (x : Kh) = Sum.elim X (Sum.elim (fun l' => ι (chartCoordValue zc l'.1))
          (Sum.elim (fun i => ((lam i.1 : D.R) : Kh)) (fun k => ((phi k : D.R) : Kh)))) (σ l)) ∧
    (∃ B₀ : Subalgebra Λ Kh, B₀ = Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ I, x = (lam i : Kh) ∨ x = (lam i : Kh)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹} ∪
        Set.range (fun k => ((phi k : D.R) : Kh))) ∧
      h₀ ∈ B₀ ∧ h₀ ≠ 0 ∧ (D.R : Subalgebra Λ Kh) = Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹}))

def IsProductOverSomeZariskiChart {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (FGh : TorusGrading Λ Kh (jj + r))
    (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (D : FormallyEtaleDoubleChart (p := p) Λ Kh kb Kb) : Prop :=
  ∃ zc : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc ∧ IsProductOverZariskiChart F FGh ι X D zc

def IsGradedDoubleChart {V : PerfectCompleteValuation p O} {Λ Kh kb Kb : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh] [CommRing kb] [Field Kb]
    [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] {n : ℕ} (T : TiltPairWithChartBasis V Λ Kh kb Kb n)
    (D : FormallyEtaleDoubleChart (p := p) Λ Kh kb Kb) : Prop :=
  ∃ (𝒮 : (Fin n → ℤ) → AddSubgroup D.S) (_ : GradedRing 𝒮),
    (∀ l, ∃ g, D.C.coord l ∈ 𝒮 g) ∧ D.C.equation p ∈ 𝒮 0 ∧
    (∀ g (s : D.S), s ∈ 𝒮 g → ∀ x : D.R, D.ι x = Ideal.Quotient.mk _ s → (x : Kh) ∈ T.F.G.pc g) ∧
    (∀ g (s : D.S), s ∈ 𝒮 g → ∀ x : D.Rb, D.ιb x = Ideal.Quotient.mk _ s → (x : Kb) ∈ T.Fb.G.pc g) ∧
    (∀ g (x : D.R), (x : Kh) ∈ T.F.G.pc g → ∃ s ∈ 𝒮 g, D.ι x = Ideal.Quotient.mk _ s) ∧
    (∀ g (x : D.Rb), (x : Kb) ∈ T.Fb.G.pc g → ∃ s ∈ 𝒮 g, D.ιb x = Ideal.Quotient.mk _ s)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
