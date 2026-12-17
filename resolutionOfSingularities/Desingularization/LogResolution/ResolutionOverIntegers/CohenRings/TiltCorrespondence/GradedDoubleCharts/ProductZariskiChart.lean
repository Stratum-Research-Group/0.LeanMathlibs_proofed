import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MixedLaurentExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.FromZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

def IsProductZariskiChartOver {Λ K Kh : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] {jj r : ℕ}
    (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (α : Fin r → ℕ)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback Fh.X Fh.π) Fh.X) : Prop :=
  ∃ (I : Finset (Fin r)) (J : Finset (Fin zc.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (e : ℕ)
    (lam : Fin r → Kh) (phi : Fin e → Kh) (h₀ : Kh),
    J ⊆ zc.C.xs ∧
    (∀ l ∈ zc.C.xs, l ∉ J → ι (coordinateValue zc l) ≠ 0 ∧ (ι (coordinateValue zc l))⁻¹ ∈ zh.A) ∧
    (∀ i (hi : i ∈ I), lam i ∈ zh.A ∧ lam i ≠ 0 ∧ (lam i)⁻¹ ∈ zh.A ∧ ι (coordinateValue zc (μ ⟨i, hi⟩).1) = X i / lam i ∧
      ∃ l, coordinateValue zc (μ ⟨i, hi⟩).1 ∈ F.G.pc l ∧ lam i ∈ Fh.G.pc (torusWeight jj r i - extendWeight jj r l)) ∧
    (∀ i ∉ I, X i ∈ zh.A ∧ X i ≠ 0 ∧ (X i)⁻¹ ∈ zh.A) ∧
    (∀ k, phi k ∈ zh.A ∧ ∃ g, phi k ∈ Fh.G.pc g) ∧
    (∀ P : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) K,
      MvPolynomial.eval₂ ι.toRingHom (Sum.elim (fun i => lam i.1) (Sum.elim (fun i => X i.1) phi)) P = 0 → P = 0) ∧
    (∃ (σ : Fin zh.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ J} ⊕ {i : Fin r // i ∈ I} ⊕ Fin e) (Φ : zc.S →+* zh.S),
      (∀ l i, σ l = Sum.inl i → coordinateValue zh l = X i) ∧
      (∀ l (l' : {l : Fin zc.n // l ∉ J}), σ l = Sum.inr (Sum.inl l') → Φ (zc.C.coord l'.1) = zh.C.coord l) ∧
      (∀ l (i : {i : Fin r // i ∈ I}), σ l = Sum.inr (Sum.inr (Sum.inl i)) →
        ∃ x : zh.A, (x : Kh) = lam i.1 ∧ zh.fch.ι x = Ideal.Quotient.mk _ (zh.C.coord l)) ∧
      (∀ l k, σ l = Sum.inr (Sum.inr (Sum.inr k)) →
        ∃ x : zh.A, (x : Kh) = phi k ∧ zh.fch.ι x = Ideal.Quotient.mk _ (zh.C.coord l)) ∧
      (∀ (a : zc.A) (x : zh.A) (s₀ : zc.S), (x : Kh) = ι (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
        zh.fch.ι x = Ideal.Quotient.mk _ (Φ s₀)) ∧
      (∀ l, l ∈ zh.C.xs ↔ ∃ i, σ l = Sum.inl i) ∧ (∀ l i, σ l = Sum.inl i → zh.C.α l = α i)) ∧
    (∃ B₀ : Subalgebra Λ Kh, B₀ = Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ I, x = lam i ∨ x = (lam i)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹} ∪ Set.range phi) ∧
      h₀ ∈ B₀ ∧ h₀ ≠ 0 ∧ zh.A = Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹}))

def ProductDoubleChartOfProductZariskiChart (Λ κ : Type u) [CommRing Λ] [Field κ] : Prop :=
  ∀ (K Kh Kb : Type u) [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field Kb] [Algebra κ Kb] (jj r : ℕ)
    (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh (jj + r)) (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (α : Fin r → ℕ)
    (AA : Subalgebra Λ Kh) (g : Kh) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh κ Kb)
    (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (zh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback Fh.X Fh.π) Fh.X),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA → Fh.X = spec AA → g ∈ AA → g ≠ 0 → D.R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse AA g →
    D.IsFromZariskiChart zh → IsProductZariskiChartOver F Fh ι X α zc zh → IsProductDoubleChartOver F Fh.G ι X D zc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
