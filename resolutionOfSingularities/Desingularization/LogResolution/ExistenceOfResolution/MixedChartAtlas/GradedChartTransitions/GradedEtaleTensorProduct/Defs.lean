import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
section

universe u v

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ExistsEtaleNeighborhood : Prop := ∀ (P : Type v) (Λ SB : Type u) [CommRing P] [CommRing Λ] [CommRing SB] (τB : P →+* SB),
  τB.FormallyEtale → τB.EssFiniteType → ∀ (θ : P →+* Λ) (I : Ideal Λ) (φ : SB →+* Λ ⧸ I),
  φ.comp τB = (Ideal.Quotient.mk I).comp θ →
  ∃ (E : Type u) (_ : CommRing E) (κ : Λ →+* E) (ψ : SB →+* E) (r : E →+* Λ ⧸ I),
    κ.FormallyEtale ∧ κ.EssFiniteType ∧ ψ.comp τB = κ.comp θ ∧ r.comp κ = Ideal.Quotient.mk I ∧
    r.comp ψ = φ ∧ ∀ z : E, ∃ y : Λ, z - κ y ∈ I.map κ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.GradedEtaleBaseChange : Prop := ∀ (l nB : ℕ) (S E : Type u) [CommRing S] [CommRing E] (𝒜 : (Fin l → ℤ) → AddSubgroup S)
  [GradedRing 𝒜] (κ : MvPolynomial (Fin nB) (𝒜 0) →+* E), κ.FormallyEtale → κ.EssFiniteType →
  ∃ (S₁ : Type u) (_ : CommRing S₁) (𝒜₁ : (Fin l → ℤ) → AddSubgroup S₁) (_ : GradedRing 𝒜₁) (ι₁ : S →+* S₁)
    (j : E →+* S₁),
    (∀ w s, s ∈ 𝒜 w → ι₁ s ∈ 𝒜₁ w) ∧ (∀ x, j x ∈ 𝒜₁ 0) ∧
    (∀ a : 𝒜 0, j (κ (MvPolynomial.C a)) = ι₁ (a : S)) ∧
    (MvPolynomial.eval₂Hom ι₁ (fun i => j (κ (MvPolynomial.X i)))).FormallyEtale ∧
    (MvPolynomial.eval₂Hom ι₁ (fun i => j (κ (MvPolynomial.X i)))).EssFiniteType ∧
    (∀ (T : Type u) [CommRing T] (f : S →+* T) (g : E →+* T), (∀ a : 𝒜 0, g (κ (MvPolynomial.C a)) = f (a : S)) →
      ∃ h : S₁ →+* T, h.comp ι₁ = f ∧ h.comp j = g) ∧
    ∀ z : S₁, z ∈ AddSubmonoid.closure {x | ∃ s e, x = ι₁ s * j e}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ExistsDegreeZeroUnitFactor : Prop := ∀ (l : ℕ) (S : Type u) [CommRing S] (𝒜 : (Fin l → ℤ) → AddSubgroup S) [GradedRing 𝒜]
  (a b v : S), a ∈ 𝒜 0 → b ∈ 𝒜 0 → IsUnit v → a = v * b → ∃ w ∈ 𝒜 0, IsUnit w ∧ a = w * b

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.MapEquationSubMemSpanMonomial : Prop := ∀ (p nB : ℕ) (SB S₁ : Type u) [CommRing SB] [CommRing S₁] (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB)
  (ψ Φ₁ : SB →+* S₁) (T : S₁) (bv : Fin nB → S₁),
  (∀ i, ψ (CB.coord i) = Φ₁ (CB.coord i) + Φ₁ (CB.logCoordOrOne i) * T * bv i) →
  (∀ s, ψ s - Φ₁ s ∈ Ideal.span (Set.range fun i => T * bv i)) →
  ψ (CB.equation p) - Φ₁ (CB.equation p) ∈ Ideal.span (Set.range fun i => Φ₁ (∏ j, CB.coord j ^ CB.α j) * T * bv i)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
