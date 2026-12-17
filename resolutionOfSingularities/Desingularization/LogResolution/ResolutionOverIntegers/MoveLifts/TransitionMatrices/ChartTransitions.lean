import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {V : PointSpace k K'}
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

noncomputable def localEquation {r' : ℕ} {R : Subalgebra k K'} (D : GradedLocalTau p F₀ N X' V Vp r' R) {r : ℕ}
    (lab : {i // i ∈ D.c.C.xs} ⊕ Fin r' ≃ Fin r) (kk : Fin r) : K' :=
  match lab.symm kk with
  | Sum.inl i => ((D.c.σ (D.c.C.coord i.1) : D.c.A) : K')
  | Sum.inr _ => 1

noncomputable def labelledGlobalCoord {r' : ℕ} {R : Subalgebra k K'} (D : GradedLocalTau p F₀ N X' V Vp r' R) {r : ℕ}
    (lab : {i // i ∈ D.c.C.xs} ⊕ Fin r' ≃ Fin r) (kk : Fin r) : TorsorLaurentRing p D.c.C r' :=
  match lab.symm kk with
  | Sum.inl i => torsorCoord (p := p) (r' := r') D.c.C i.1
  | Sum.inr e => algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin D.c.n ⊕ Fin r') (SpecialFiberRing p D.c.C))

noncomputable def labelledTorsorVar {r' : ℕ} {R : Subalgebra k K'} (D : GradedLocalTau p F₀ N X' V Vp r' R) {r : ℕ}
    (lab : {i // i ∈ D.c.C.xs} ⊕ Fin r' ≃ Fin r) (kk : Fin r) : TorsorLaurentRing p D.c.C r' :=
  match lab.symm kk with
  | Sum.inl i => algebraMap _ _ (MvPolynomial.X (Sum.inl i.1) : MvPolynomial (Fin D.c.n ⊕ Fin r') (SpecialFiberRing p D.c.C))
  | Sum.inr e => algebraMap _ _ (MvPolynomial.X (Sum.inr e) : MvPolynomial (Fin D.c.n ⊕ Fin r') (SpecialFiberRing p D.c.C))

set_option maxHeartbeats 1600000 in
structure ChartTransition {r₁ r₂ r : ℕ} {R₁ R₂ : Subalgebra k K'} (D₁ : GradedLocalTau p F₀ N X' V Vp r₁ R₁)
    (D₂ : GradedLocalTau p F₀ N X' V Vp r₂ R₂) (lab₁ : {i // i ∈ D₁.c.C.xs} ⊕ Fin r₁ ≃ Fin r)
    (lab₂ : {i // i ∈ D₂.c.C.xs} ⊕ Fin r₂ ≃ Fin r) (R : Subalgebra k K') where
  dS : D₁.c.S
  hom : ∃ w, dS ∈ D₁.𝒜 w
  unit : IsUnitIn R ((D₁.c.σ dS : D₁.c.A) : K')
  cov : ∀ s₂ : D₂.c.S, ∃ (s₁ : D₁.c.S) (m : ℕ),
    ((D₂.c.σ s₂ : D₂.c.A) : K') * ((D₁.c.σ dS : D₁.c.A) : K') ^ m = ((D₁.c.σ s₁ : D₁.c.A) : K')
  ovl : TorsorLaurentRing p D₂.c.C r₂ →+* Localization.Away (ofChartRing (p := p) (r' := r₁) D₁.c.C dS)
  hS : ∀ (s₂ : D₂.c.S) (s₁ : D₁.c.S) (m : ℕ),
    ((D₂.c.σ s₂ : D₂.c.A) : K') * ((D₁.c.σ dS : D₁.c.A) : K') ^ m = ((D₁.c.σ s₁ : D₁.c.A) : K') →
    ovl (ofChartRing (p := p) (r' := r₂) D₂.c.C s₂) * algebraMap _ _ (ofChartRing (p := p) (r' := r₁) D₁.c.C dS) ^ m =
      algebraMap _ _ (ofChartRing (p := p) (r' := r₁) D₁.c.C s₁)
  hX : ∀ kk, ovl (labelledGlobalCoord D₂ lab₂ kk) = algebraMap _ _ (labelledGlobalCoord D₁ lab₁ kk)
  hL : ∀ kk (s₁ : D₁.c.S) (m : ℕ),
    ((D₁.c.σ s₁ : D₁.c.A) : K') = ((D₁.c.σ dS : D₁.c.A) : K') ^ m * (localEquation D₁ lab₁ kk / localEquation D₂ lab₂ kk) →
    ovl (labelledTorsorVar D₂ lab₂ kk) * algebraMap _ _ (ofChartRing (p := p) (r' := r₁) D₁.c.C dS) ^ m =
      algebraMap _ _ (labelledTorsorVar D₁ lab₁ kk * ofChartRing (p := p) (r' := r₁) D₁.c.C s₁)
  hU : ∀ i ∉ D₂.c.C.xs,
    ovl (algebraMap _ _ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin D₂.c.n ⊕ Fin r₂) (SpecialFiberRing p D₂.c.C))) = 0

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
