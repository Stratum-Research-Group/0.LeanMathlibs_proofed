import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductZariskiChartCoordValues
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {p : ℕ} [Fact p.Prime]

def GradedZariskiChartOverMixedLaurentExtension (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K K' : Type u) [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (j : ℕ)
    (F : EquivariantBoundaryVariety Λ K j) (F' : EquivariantBoundaryVariety Λ K' j) (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (h : K) (l : Fin j → ℤ)
    (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K'),
    IsHomogeneousZariskiChart F zc → h ∈ zc.A → h ∈ F.G.pc l → h ≠ 0 → AlgebraicIndependent K z → (∀ i, ∃ g, z i ∈ F'.G.pc g) →
    F'.p = F.p → (∀ (l : Fin j → ℤ) (x : K), x ∈ F.G.pc l → algebraMap K K' x ∈ F'.G.pc l) →
    spec (awayMixedLaurentExtension zc.A h z) ⊆ F'.X →
    (∀ R' ∈ spec (awayMixedLaurentExtension zc.A h z), pullback F'.X F'.π R' = pullToExtension F.X (pullback F.X F.π) R') →
    ∃ zc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F'.X F'.π) F'.X, zc'.A = awayMixedLaurentExtension zc.A h z ∧ F'.G.IsHomogeneous zc'.A ∧
      ∃ (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) zc'.C j) (σ : Fin zc'.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂))
        (Φ : zc.S →+* zc'.S),
        (∀ i ∈ zc'.C.xs, ((zc'.xA i : zc'.A) : K') ∈ F'.G.pc (𝒢.wt i)) ∧
        IsGradedChartMap 𝒢 F'.G zc'.A (zc'.C.definingEquation p) zc'.fch.ι ∧
        (∀ k, z k ∈ F'.G.pc (𝒢.wt (σ.symm (Sum.inr k)))) ∧
        (∀ l, coordinateValue zc' l = Sum.elim (fun l' => algebraMap K K' (coordinateValue zc l')) z (σ l)) ∧
        (∀ l l', σ l = Sum.inl l' → Φ (zc.C.coord l') = zc'.C.coord l) ∧
        (∀ (a : zc.A) (x : zc'.A) (s₀ : zc.S), (x : K') = algebraMap K K' (a : K) →
          zc.fch.ι a = Ideal.Quotient.mk _ s₀ → zc'.fch.ι x = Ideal.Quotient.mk _ (Φ s₀)) ∧
        (∀ l, l ∈ zc'.C.xs ↔ ∃ l', σ l = Sum.inl l' ∧ l' ∈ zc.C.xs) ∧
        (∀ l l', σ l = Sum.inl l' → zc'.C.α l = zc.C.α l') ∧
        ∀ i : Fin e₁, IsUnit (zc'.C.coord (σ.symm (Sum.inr (Fin.castAdd e₂ i))))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
