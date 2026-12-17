import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalDimensionCounts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight extendWeight IsBoundaryConnected)

universe u

def adjoinInverse {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) (h : K) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ {h⁻¹})

section

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime]

def IsGradedChartMap {k : Type u} [CommRing k] [Algebra k K] {j n : ℕ} {S : Type u} [CommRing S]
    {C : StrictLogChart p n S} (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) C j) (G : TorusGrading k K j) (A : Subalgebra k K) (ρ : S)
    (ι : A →+* S ⧸ Ideal.span {ρ}) : Prop :=
  (∀ (l : Fin j → ℤ) (a : A), (a : K) ∈ G.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = ι a) ∧
  ∀ (l : Fin j → ℤ), ∀ s ∈ 𝒢.𝒜 l, ∀ M : ℕ, ∃ a : A, (a : K) ∈ G.pc l ∧
    ∃ y : S, Ideal.Quotient.mk _ s - ι a = Ideal.Quotient.mk _ (C.monomial ^ M * y)

def IsHomogeneousZariskiChart {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) U) : Prop :=
  F.G.IsHomogeneous c.A ∧ ∃ 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) c.C j,
    (∀ i ∈ c.C.xs, ((c.xA i : c.A) : K) ∈ F.G.pc (𝒢.wt i)) ∧ IsGradedChartMap 𝒢 F.G c.A (c.C.definingEquation p) c.fch.ι

variable {κ Kb : Type u} [Field κ] [Field Kb] [Algebra κ Kb]

def IsGradedDoubleChart {j : ℕ} (G : TorusGrading Λ K j) (Gb : TorusGrading κ Kb j) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) : Prop :=
  G.IsHomogeneous D.R ∧ Gb.IsHomogeneous D.Rb ∧ ∃ 𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) D.C j,
    IsGradedChartMap 𝒢 G D.R (D.C.definingEquation p) D.ι ∧ IsGradedChartMap 𝒢 Gb D.Rb (p : D.S) D.ιb

end


section

variable {p : ℕ} [Fact p.Prime]

def ExistsGradedTiltOfChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₃ : Type u) [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (jj r : ℕ) (F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r))
    (AA : Subalgebra Λ K₃) (α : Fin r → ℕ) (X : Fin r → AA) (N c : ℕ) (w : Fin r ⊕ Fin N → (Fin (jj + r) → ℤ))
    (ψ : PresentationRing Λ r N →ₐ[Λ] AA) (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA → F₃.X = spec AA → F₃.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F₃ t → F₃.G.IsHomogeneous AA →
    (∀ R ∈ F₃.X, IsStrictNormalCrossingsPrincipal (pullback F₃.X F₃.π) R) → (∀ i, 1 ≤ α i) →
    (∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {∏ i, ((X i : AA) : K₃) ^ α i}) →
    (∀ i, ((X i : AA) : K₃) ∈ F₃.G.pc (torusWeight jj r i)) →
    (∀ i, (Ideal.span {X i} : Ideal AA).IsPrime) → (∀ i i', Ideal.span {X i} = (Ideal.span {X i'} : Ideal AA) → i = i') →
    Function.Surjective ψ → (∀ i, ψ (MvPolynomial.X (Sum.inl i)) = X i) → (∀ i, w (Sum.inl i) = torusWeight jj r i) →
    (∀ v, ((ψ (MvPolynomial.X v) : AA) : K₃) ∈ F₃.G.pc (w v)) →
    MvPolynomial.IsWeightedHomogeneous w g₀ (-(∑ i, α i • w (Sum.inl i))) →
    ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0 →
    (∀ l, MvPolynomial.IsWeightedHomogeneous w (h l) (-(∑ i, α i • w (Sum.inl i))) ∧
      ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0) →
    IsFreeConormalPresentation w ψ p α t g₀ h f δ₁ →
    (∀ I : Finset (Fin r), I.Nonempty →
      ∀ P : Ideal (AA ⧸ Ideal.span ((fun i => X i) '' (I : Set (Fin r)))), ∀ _ : P.IsPrime,
        IsRegularLocalRing (Localization.AtPrime P)) →
    IsBoundaryConnected F₃ → (∃ R ∈ F₃.X, (1 : K₃) ∉ pullback F₃.X F₃.π R) →
    ∃ (Kb : Type u) (_ : Field Kb) (_ : Algebra κ Kb) (_ : FaithfulSMul κ Kb) (Fb : EquivariantBoundaryVariety κ Kb (jj + r))
      (AAb : Subalgebra κ Kb) (Xb : Fin r → AAb)
      (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb ∧ Fb.X = spec AAb ∧ Fb.p = p ∧ Fb.G.IsHomogeneous AAb ∧
      (∀ R ∈ Fb.X, IsStrictNormalCrossingsPrincipal (pullback Fb.X Fb.π) R) ∧
      (∀ R ∈ Fb.X, pullback Fb.X Fb.π R = spanIn R {∏ i, ((Xb i : AAb) : Kb) ^ α i}) ∧
      (∀ i, ((Xb i : AAb) : Kb) ∈ Fb.G.pc (torusWeight jj r i)) ∧
      (∃ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R) ∧
      (∀ i, eκ (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (Xb i)) ∧
      (∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ AAb (red c))) ∧
      (∀ (g : Fin (jj + r) → ℤ) (a : AA), (a : K₃) ∈ F₃.G.pc g →
        ∃ b : AAb, (b : Kb) ∈ Fb.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
      (∀ (g : Fin (jj + r) → ℤ) (b : AAb), (b : Kb) ∈ Fb.G.pc g →
        ∃ a : AA, (a : K₃) ∈ F₃.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b)

def IsDoubleChartOfTilt {Λ K₃ κ Kb : Type u} [CommRing Λ] [Field K₃] [Algebra Λ K₃] [Field κ] [Field Kb] [Algebra κ Kb] {r : ℕ}
    (AA : Subalgebra Λ K₃) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb) : Prop :=
  (∃ (g : AA) (hb : AAb), (g : K₃) ≠ 0 ∧ (hb : Kb) ≠ 0 ∧ D.R = adjoinInverse AA (g : K₃) ∧ D.Rb = adjoinInverse AAb (hb : Kb) ∧
    eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) ∧
  (∃ e' : Fin r ↪ Fin D.n, D.C.xs = Finset.univ.map e' ∧
    ∀ i, ((D.XR (e' i) : D.R) : K₃) = ((X i : AA) : K₃) ∧ ((D.XRb (e' i) : D.Rb) : Kb) = ((Xb i : AAb) : Kb) ∧
      D.C.α (e' i) = α i) ∧
  ((D.πR : D.R) : K₃) = ∏ i, ((X i : AA) : K₃) ^ α i ∧ ((D.πRb : D.Rb) : Kb) = ∏ i, ((Xb i : AAb) : Kb) ^ α i ∧
  (∀ (a : AA) (b : AAb) (x : D.R) (xb : D.Rb), eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b →
    (x : K₃) = (a : K₃) → (xb : Kb) = (b : Kb) → D.e1 x = Ideal.Quotient.mk _ xb) ∧
  (letI := D.instCommRingChartRing; ∃ xb : Fin D.n → D.Rb, ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))

def IsGradedDoubleChartOfTilt {Λ K₃ κ Kb : Type u} [CommRing Λ] [Field K₃] [Algebra Λ K₃] [Field κ] [Field Kb] [Algebra κ Kb] {n r : ℕ}
    (F₃ : EquivariantBoundaryVariety Λ K₃ n) (Fb : EquivariantBoundaryVariety κ Kb n) (AA : Subalgebra Λ K₃) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ)
    (X : Fin r → AA) (Xb : Fin r → AAb)
    (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb) : Prop :=
  (∃ (g : AA) (hb : AAb) (l : Fin n → ℤ), (g : K₃) ∈ F₃.G.pc l ∧ (hb : Kb) ∈ Fb.G.pc l ∧ (g : K₃) ≠ 0 ∧
    (hb : Kb) ≠ 0 ∧ D.R = adjoinInverse AA (g : K₃) ∧ D.Rb = adjoinInverse AAb (hb : Kb) ∧
    eκ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) ∧
  IsDoubleChartOfTilt AA AAb α X Xb eκ D ∧ IsGradedDoubleChart F₃.G Fb.G D ∧
  (letI := D.instCommRingChartRing; ∃ xb : Fin D.n → D.Rb, (∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧
    (∀ l, ∃ w : Fin n → ℤ, ((xb l : D.Rb) : Kb) ∈ Fb.G.pc w) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p xb)

end


section

variable {p : ℕ} [Fact p.Prime]

def IsProductDoubleChartOver {Λ K Kh κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field κ]
    [Field Kb] [Algebra κ Kb] {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (FGh : TorusGrading Λ Kh (jj + r)) (ι : K →ₐ[Λ] Kh)
    (X : Fin r → Kh) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh κ Kb) (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) : Prop :=
  ∃ (I : Finset (Fin r)) (J : Finset (Fin zc.n)) (μ : {i // i ∈ I} ≃ {l // l ∈ J}) (e : ℕ)
    (lam : Fin r → D.R) (phi : Fin e → D.R) (h₀ : Kh),
    J ⊆ zc.C.xs ∧
    (∀ l ∈ zc.C.xs, l ∉ J → ∃ u : D.R, IsUnit u ∧ (u : Kh) = ι ((zc.xA l : zc.A) : K)) ∧
    (∀ i (hi : i ∈ I), IsUnit (lam i) ∧ ι ((zc.xA (μ ⟨i, hi⟩).1 : zc.A) : K) = X i / ((lam i : D.R) : Kh) ∧
      ∃ l, ((zc.xA (μ ⟨i, hi⟩).1 : zc.A) : K) ∈ F.G.pc l ∧
        ((lam i : D.R) : Kh) ∈ FGh.pc (torusWeight jj r i - extendWeight jj r l)) ∧
    (∀ i ∉ I, ∃ x : D.R, (x : Kh) = X i ∧ IsUnit x) ∧
    (∀ k, ∃ g, ((phi k : D.R) : Kh) ∈ FGh.pc g) ∧
    (∀ P : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) K,
      MvPolynomial.eval₂ ι.toRingHom (Sum.elim (fun i => ((lam i.1 : D.R) : Kh))
        (Sum.elim (fun i => X i.1) (fun k => ((phi k : D.R) : Kh)))) P = 0 → P = 0) ∧
    (∃ B₀ : Subalgebra Λ Kh, B₀ = Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ I, x = (lam i : Kh) ∨ x = (lam i : Kh)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹} ∪
        Set.range (fun k => ((phi k : D.R) : Kh))) ∧
      h₀ ∈ B₀ ∧ h₀ ≠ 0 ∧ (D.R : Subalgebra Λ Kh) = Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹})) ∧
    (∃ (σ : Fin D.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ J} ⊕ {i : Fin r // i ∈ I} ⊕ Fin e)
      (Φ : zc.S →+* D.S),
      (∀ l i, σ l = Sum.inl i → ((D.XR l : D.R) : Kh) = X i ∧ l ∈ D.C.xs) ∧
      (∀ l (l' : {l : Fin zc.n // l ∉ J}), σ l = Sum.inr (Sum.inl l') → Φ (zc.C.coord l'.1) = D.C.coord l) ∧
      (∀ l (i : {i : Fin r // i ∈ I}), σ l = Sum.inr (Sum.inr (Sum.inl i)) →
        D.ι (lam i.1) = Ideal.Quotient.mk _ (D.C.coord l)) ∧
      (∀ l k, σ l = Sum.inr (Sum.inr (Sum.inr k)) → D.ι (phi k) = Ideal.Quotient.mk _ (D.C.coord l)) ∧
      (∀ (a : zc.A) (x : D.R) (s₀ : zc.S), (x : Kh) = ι (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
        D.ι x = Ideal.Quotient.mk _ (Φ s₀)))

def HasSectionsOverHomogeneousCharts {Λ K Kh : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] {jj n : ℕ}
    (F : EquivariantBoundaryVariety Λ K jj) (Fh : EquivariantBoundaryVariety Λ Kh n) (ι : K →ₐ[Λ] Kh) : Prop :=
  ∀ (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (R₀ : Subalgebra Λ K), IsHomogeneousZariskiChart F zc → R₀ ∈ spec zc.A →
    ∃ (h : K) (P : Subalgebra Λ Kh) (ρ : P →ₐ[Λ] adjoinInverse zc.A h),
      h ∈ zc.A ∧ h ≠ 0 ∧ R₀ ∈ spec (adjoinInverse zc.A h) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart P ∧
      spec P = {R | R ∈ Fh.X ∧ ∀ a ∈ adjoinInverse zc.A h, ι a ∈ R} ∧
      ∀ (a : adjoinInverse zc.A h) (ha : ι (a : K) ∈ P), ρ ⟨ι (a : K), ha⟩ = a

end


section

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']

def IsLocallyMixedLaurentOver (X : PointSpace Λ K) (X' : PointSpace Λ K') : Prop :=
  ∀ R' ∈ X', ∃ (Ach : Subalgebra Λ K) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K') (h : K'),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ach ∧ spec Ach ⊆ X ∧ AlgebraicIndependent K z ∧
    h ∈ Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹}) ∧
    h ≠ 0 ∧
    R' ∈ spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})) ∧
    spec (Algebra.adjoin Λ ((mapToExtensionField (K' := K') Ach : Set K') ∪ Set.range z ∪
      {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} ∪ {h⁻¹})) ⊆ X'

def HasGenericPointOfFibers (X : PointSpace Λ K) (X' : PointSpace Λ K') : Prop :=
  ∀ R₀ ∈ X, ∃ η ∈ X', Dominates (comapBase η) R₀ ∧ ∀ R' ∈ X', Dominates (comapBase R') R₀ → R' ≤ η

end

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsTiltWithProductStructure (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj), F.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t → Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F) →
    (∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) → (∃ R ∈ F.X, (1 : K) ∉ pullback F.X F.π R) → IsBoundaryConnected F →
    ∃ (Kh : Type u) (_ : Field Kh) (_ : Algebra Λ Kh) (_ : FaithfulSMul Λ Kh)
      (Kb : Type u) (_ : Field Kb) (_ : Algebra κ Kb) (_ : FaithfulSMul κ Kb)
      (ι : K →ₐ[Λ] Kh) (_ : Algebra K Kh) (_ : IsScalarTower Λ K Kh) (r : ℕ) (α : Fin r → ℕ)
      (T : TiltPairWithChartBasis V Λ Kh κ Kb t (jj + r)) (AA : Subalgebra Λ Kh) (AAb : Subalgebra κ Kb) (X : Fin r → AA)
      (Xb : Fin r → AAb) (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i}),
      (∀ x : K, algebraMap K Kh x = ι x) ∧ T.red = red ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters T.F t ∧
      (∀ R ∈ T.F.X, ∃ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) ∧
      (∀ R₀ ∈ F.X, ∃ R ∈ T.F.X, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) ∧
      (∀ i, 1 ≤ α i) ∧
      (∀ R ∈ T.F.X, pullback T.F.X T.F.π R = spanIn R {∏ i, ((X i : AA) : Kh) ^ α i}) ∧
      (∀ R ∈ T.Fb.X, pullback T.Fb.X T.Fb.π R = spanIn R {∏ i, ((Xb i : AAb) : Kb) ^ α i}) ∧
      (∀ R ∈ T.F.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) →
        pullback T.F.X T.F.π R = spanIn R (ι '' pullback F.X F.π R₀)) ∧
      (∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → ι x ∈ T.F.G.pc (extendWeight jj r l)) ∧
      (∀ i, ((X i : AA) : Kh) ∈ T.F.G.pc (torusWeight jj r i) ∧ ((Xb i : AAb) : Kb) ∈ T.Fb.G.pc (torusWeight jj r i)) ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA ∧ T.F.G.IsHomogeneous AA ∧ T.F.X = spec AA ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb ∧ T.Fb.G.IsHomogeneous AAb ∧ T.Fb.X = spec AAb ∧
      (∀ i, (Ideal.span {X i} : Ideal AA).IsPrime ∧ (Ideal.span {Xb i} : Ideal AAb).IsPrime) ∧
      (∀ i, eκ (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (Xb i)) ∧
      (∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ AAb (red c))) ∧
      (∀ (g : Fin (jj + r) → ℤ) (a : AA), (a : Kh) ∈ T.F.G.pc g →
        ∃ b : AAb, (b : Kb) ∈ T.Fb.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
      (∀ (g : Fin (jj + r) → ℤ) (b : AAb), (b : Kb) ∈ T.Fb.G.pc g →
        ∃ a : AA, (a : Kh) ∈ T.F.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
      (∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) ∧
      (∀ R ∈ T.F.X, (1 : Kh) ∉ pullback T.F.X T.F.π R → ∀ O' : PointSpace Λ Kh, IsOpenSubspace O' T.F.X → T.F.G.IsCoveredByHomogeneousCharts O' →
        R ∈ O' → ∃ D ∈ T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ IsGradedDoubleChartOfTilt T.F T.Fb AA AAb α X Xb eκ D) ∧
      (∀ Rb ∈ T.Fb.X, (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb → ∀ Ob : PointSpace κ Kb, IsOpenSubspace Ob T.Fb.X →
        T.Fb.G.IsCoveredByHomogeneousCharts Ob → Rb ∈ Ob → ∃ D ∈ T.ch, Rb ∈ spec D.Rb ∧ spec D.Rb ⊆ Ob ∧ IsGradedDoubleChartOfTilt T.F T.Fb AA AAb α X Xb eκ D) ∧
      (∀ D ∈ T.ch, ∃ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc ∧
        IsProductDoubleChartOver F T.F.G ι (fun i => ((X i : AA) : Kh)) D zc) ∧
      (∀ R ∈ T.F.X, (1 : Kh) ∉ pullback T.F.X T.F.π R → ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) →
        (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) → ∀ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc →
        R₀ ∈ spec zc.A → ∀ O' : PointSpace Λ Kh, IsOpenSubspace O' T.F.X → T.F.G.IsCoveredByHomogeneousCharts O' → R ∈ O' →
        ∃ D ∈ T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ IsGradedDoubleChartOfTilt T.F T.Fb AA AAb α X Xb eκ D ∧
          IsProductDoubleChartOver F T.F.G ι (fun i => ((X i : AA) : Kh)) D zc) ∧
      (∀ (Tm : IdealSheaf Λ K) (r₀ : ℕ), 0 < r₀ →
        (∀ R ∈ F.X, ∃ t', Tm R = spanIn R {t'} ∧ pullback F.X F.π R = spanIn R {t' ^ r₀}) →
        ∃ γ : Fin r → ℕ, (∀ i, α i = r₀ * γ i) ∧
          ∀ R' ∈ T.F.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R') → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') →
            ∀ t', Tm R₀ = spanIn R₀ {t'} → ∃ u, IsUnitIn R' u ∧ ι t' = u * ∏ i, ((X i : AA) : Kh) ^ γ i) ∧
      IsLocallyMixedLaurentOver F.X T.F.X ∧ HasGenericPointOfFibers F.X T.F.X ∧
      (∃ φ' : (Fin jj → ℤ) →+ (Fin (jj + r) → ℤ), Function.Injective φ' ∧ ∀ l, φ' l = extendWeight jj r l) ∧
      HasSectionsOverHomogeneousCharts (p := p) F T.F ι ∧
      (∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ Kh t) (τP : TiltPoint V κ Kb), D'.Corresponds V P τP →
        ((∃ j, D.IsChartLift V P j) ↔ (∃ τ, D.IsChartForm V τP τ))) ∧
      (∀ D ∈ T.ch, ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ Kh t) (τP : TiltPoint V κ Kb), D.Corresponds V P τP →
        ∀ (O' : PointSpace Λ Kh) (Ob : PointSpace κ Kb) (R : Subalgebra Λ Kh) (Rb : Subalgebra κ Kb),
        IsOpenSubspace O' T.F.X → IsOpenSubspace Ob T.Fb.X → IsCenterOfUntiltPointIn T.F.X P R → IsCenterOfTiltPointIn T.Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
        ∃ D' ∈ T.ch, D'.Corresponds V P τP ∧ spec D'.R ⊆ O' ∧ spec D'.Rb ⊆ Ob)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
