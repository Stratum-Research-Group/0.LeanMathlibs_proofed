import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def SupremumOnChart : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ I, IsCoherentIdeal V I → F.G.IsHomogeneousIdeal V I → IsCosupportedIn V I (pullback F.X F.π) →
  ∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R → ∃ Ach : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ V ∧
    ∃ (d : ℕ) (T' : Finset K), 0 < d ∧ (∀ f ∈ T', f ∈ Ach) ∧
      IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T' : Set K)) (pullback F.X F.π) ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, (∃ R' ∈ spec Ach, IsCenter P R') → ballSupNorm F V T I P ^ d = ⨆ f ∈ T', P.seminorm f

def SupremumInvariantUnderTorusTwist : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ I, IsCoherentIdeal V I → F.G.IsHomogeneousIdeal V I → IsCosupportedIn V I (pullback F.X F.π) →
  ∀ (Ach : Subalgebra Λ K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach → F.G.IsHomogeneous Ach → spec Ach ⊆ V →
  ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ R ∈ spec Ach, IsCenter P R → ∀ g : Fin j → (UntiltField Vp P.ξ)ˣ,
    (∀ k', untiltFieldNorm Vp P.ξ ((g k' : UntiltField Vp P.ξ) - 1) < 1) →
    ∃ Pg ∈ boundaryPoints (Vp := Vp) (t := t) F V, IsCenter Pg R ∧ ballSupNorm F V T I Pg = ballSupNorm F V T I P ∧
      ∀ (L : Finset (Fin j → ℤ)) (fl : (Fin j → ℤ) → K) (hR : ∀ l ∈ L, fl l ∈ P.R),
        (∀ l ∈ L, fl l ∈ Ach ∧ fl l ∈ F.G.pc l) →
        Pg.seminorm (∑ l ∈ L, fl l) = (untiltFieldNorm Vp P.ξ (∑ l ∈ L.attach, ((∏ k', g k' ^ l.1 k' : (UntiltField Vp P.ξ)ˣ) : UntiltField Vp P.ξ) *
            P.η ⟨fl l.1, hR l.1 l.2⟩) : ℝ)
end

section
variable (Λ : Type u) [CommRing Λ]

def IdealOfLocalChartData : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime]
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ}
  (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (G : UntiltPoint Vp Λ K t → ℝ), TubeCoveredByUntiltPoints Vp t F →
  (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) → F.G.IsCoveredByHomogeneousCharts V → (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, 0 ≤ G P) →
  (∀ R ∈ V, (1 : K) ∉ pullback F.X F.π R → ∃ Ach : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ R ∈ spec Ach ∧ spec Ach ⊆ V ∧
    ∃ (d : ℕ) (T' : Finset K), 0 < d ∧ (∀ f ∈ T', f ∈ Ach) ∧
      IsCosupportedIn (spec Ach) (fun R' => spanIn R' (T' : Set K)) (pullback F.X F.π) ∧
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, (∃ R' ∈ spec Ach, IsCenter P R') → G P ^ d = ⨆ f ∈ T', P.seminorm f) →
  ∃ (d : ℕ) (J : IdealSheaf Λ K), 0 < d ∧ IsCoherentIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, G P ^ d = untiltIdealNorm V J P
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
