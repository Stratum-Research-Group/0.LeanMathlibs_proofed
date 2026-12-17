import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedChartLiftData

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

structure TranslatedCoordinateChart {k K : Type u} [Field k] [Field K] [Algebra k K] (r M E nB : ℕ) (X : Fin r → K) (T : K) where
  A : Subalgebra k K
  T_mem : T ∈ A
  θA : Fin M → K
  θB : Fin M → K
  ω : Fin E → K
  bix : Fin nB → Fin E
  bix_inj : Function.Injective bix
  Esh : Type u
  instCommRingResidueModel : CommRing Esh
  instAlgebraIntegralCoordinateRingResidueModel : Algebra (IntegralCoordinateRing k r M) Esh
  instAlgebraResidueModel : Algebra k Esh
  ft : Algebra.FiniteType k Esh
  unr : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) Esh
  s : Esh →ₐ[k] A ⧸ Ideal.span {(⟨T, T_mem⟩ : A)}
  s_X : ∀ l, ∃ a : A, (a : K) = X l ∧ s (algebraMap (IntegralCoordinateRing k r M) Esh (MvPolynomial.X (Sum.inl l))) = Ideal.Quotient.mk _ a
  s_θ : ∀ m, ∃ a : A, (a : K) = θA m ∧ s (algebraMap (IntegralCoordinateRing k r M) Esh (MvPolynomial.X (Sum.inr m))) = Ideal.Quotient.mk _ a
  h : MvPolynomial (Fin nB) Esh
  h0 : MvPolynomial.constantCoeff h = 1
  tau : Esh →+* Localization.Away h
  tau_k : ∀ c : k, tau (algebraMap k Esh c) =
    algebraMap (MvPolynomial (Fin nB) Esh) (Localization.Away h) (MvPolynomial.C (algebraMap k Esh c))
  sb : Localization.Away h →+* A ⧸ Ideal.span {(⟨T, T_mem⟩ : A)}
  sb_C : ∀ e, sb (algebraMap _ _ (MvPolynomial.C e : MvPolynomial (Fin nB) Esh)) = s e
  sb_b : ∀ c, ∃ a : A, (a : K) = ω (bix c) ∧ sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Esh)) = Ideal.Quotient.mk _ a
  t_θ : ∀ m, ∃ a : A, (a : K) = θB m ∧
    sb (tau (algebraMap (IntegralCoordinateRing k r M) Esh (MvPolynomial.X (Sum.inr m)))) = Ideal.Quotient.mk _ a

attribute [instance] TranslatedCoordinateChart.instCommRingResidueModel TranslatedCoordinateChart.instAlgebraIntegralCoordinateRingResidueModel TranslatedCoordinateChart.instAlgebraResidueModel TranslatedCoordinateChart.ft TranslatedCoordinateChart.unr

namespace TranslatedCoordinateChart
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r M E nB : ℕ} {X : Fin r → K} {T : K}
variable (Y : TranslatedCoordinateChart (k := k) r M E nB X T)

noncomputable abbrev baseMap : Y.Esh →+* Localization.Away Y.h :=
  (algebraMap (MvPolynomial (Fin nB) Y.Esh) (Localization.Away Y.h)).comp MvPolynomial.C

noncomputable abbrev secondSection : Y.Esh →+* Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)} := Y.sb.comp Y.tau

def extraGeneratorClasses : Set (Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)}) :=
  {y | ∃ b, ∃ a : Y.A, (a : K) = Y.ω b ∧ y = Ideal.Quotient.mk _ a}

def TranslationAtZeroEqId : Prop := ∀ ev : Localization.Away Y.h →+* Y.Esh, ev.comp Y.baseMap = RingHom.id _ →
  (∀ b, ev (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) Y.Esh)) = 0) → ev.comp Y.tau = RingHom.id _

def TranslationAdditive : Prop := ∀ (D : Type u) [CommRing D] (e₁ e₂ e₃ : Localization.Away Y.h →+* D),
  e₂.comp Y.baseMap = e₁.comp Y.baseMap → e₃.comp Y.baseMap = e₁.comp Y.tau →
  (∀ b, e₂ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) Y.Esh)) =
    e₁ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) Y.Esh)) +
    e₃ (algebraMap _ _ (MvPolynomial.X b : MvPolynomial (Fin nB) Y.Esh))) →
  e₃.comp Y.tau = e₂.comp Y.tau

def FixesMonomialCoords : Prop := ∀ l : Fin r, Y.tau (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X (Sum.inl l))) =
  Y.baseMap (algebraMap (IntegralCoordinateRing k r M) Y.Esh (MvPolynomial.X (Sum.inl l)))

def ResidueGenerated (S : Set (Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)})) : Prop :=
  IsGeneratedModTUpToUnits Y.A ⟨T, Y.T_mem⟩ Y.ω S

end TranslatedCoordinateChart

section
variable (k : Type u) [Field k]

def SecondSectionGeneratesOfFirst : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {r M E nB : ℕ} {X : Fin r → K} {T : K}
  (Y : TranslatedCoordinateChart (k := k) r M E nB X T), Y.TranslationAtZeroEqId → Y.TranslationAdditive →
  (∃ sb' : Localization.Away Y.h →+* Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)}, sb'.comp Y.baseMap = Y.secondSection ∧
    ∀ c, sb' (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)) =
      -Y.sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh))) →
  Y.ResidueGenerated (Set.range Y.s) → Y.ResidueGenerated (Set.range Y.secondSection)

def FormalTranslationOnChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {r M E nB : ℕ} {X : Fin r → K} {T : K}
  (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (p : LocalPresentation k K), Y.TranslationAtZeroEqId → Y.TranslationAdditive → Y.FixesMonomialCoords →
  IsMixedTaylorPresentation (⟨M, E, X, Y.θA, Y.ω⟩ : MixedCoordinates K r) T p → (∀ f ∈ Y.A, HasCoeffsIn (Y.A : Set K) (p.τ f)) →
  ∃ Ψ : Y.Esh →+* MvPowerSeries (Fin p.N) Y.Esh, ∀ (a : Y.A) (e : Y.Esh)
    (ha : HasCoeffsIn (Y.A : Set K) (p.τ a)), Ideal.Quotient.mk _ a = Y.secondSection e →
    reductionModT Y.A ⟨T, Y.T_mem⟩ (p.τ a) ha = MvPowerSeries.map Y.secondSection (Ψ e)

def GradedFormallyUnramifiedAfterInverting : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (A : Subalgebra k K)
  {σ : Type} [Fintype σ] (z : σ → A) (π : A), G.IsGradedSubalgebra A → (∀ s, ∃ l, (z s : K) ∈ G.pc l) → (∃ l, (π : K) ∈ G.pc l) →
  Module.Finite A (KaehlerDifferential ℤ A) →
  (∀ (Q : Ideal A) [Q.IsPrime], π ∈ Q →
    ((algebraMap A (Localization.AtPrime Q)).comp (MvPolynomial.aeval (R := ℤ) z).toRingHom).FormallyUnramified) →
  ∃ f : A, (f : K) ∈ G.pc 0 ∧ f - 1 ∈ Ideal.span {π} ∧
    ((algebraMap A (Localization.Away f)).comp (MvPolynomial.aeval (R := ℤ) z).toRingHom).FormallyUnramified

end

structure TranslatedCoordinateAtlas {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  r : ℕ
  X : Fin r → K
  T : K
  r₀ : ℕ
  M : ℕ
  E : ℕ
  nB : ℕ
  ι : Type
  fin : Finite ι
  Y : ι → TranslatedCoordinateChart (k := k) r M E nB X T
  chart : ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Y i).A ∧ spec (Y i).A ⊆ F.X
  cover : ∀ R ∈ F.X, ∃ i, R ∈ spec (Y i).A
  sep : ∀ i, MixedCoordsIsPBasis k (⟨M, E, X, (Y i).θA, (Y i).ω⟩ : MixedCoordinates K r) ∧ MixedCoordsIsPBasis k (⟨M, E, X, (Y i).θB, (Y i).ω⟩ : MixedCoordinates K r)
  etale : ∀ i, MixedCoordsIsPBasisOfChart (Y i).A (⟨M, E, X, (Y i).θA, (Y i).ω⟩ : MixedCoordinates K r) ∧
    MixedCoordsIsPBasisOfChart (Y i).A (⟨M, E, X, (Y i).θB, (Y i).ω⟩ : MixedCoordinates K r)
  T_ne : T ≠ 0
  T_X : T ∈ Subfield.closure (Set.range X)
  r₀_pos : 0 < r₀
  π_eq : ∀ R ∈ F.X, T ^ r₀ ∈ F.π R ∧ F.π R ⊆ spanIn R {T ^ r₀}
  hom : ∀ i, MixedCoordsHomogeneous F.G (⟨M, E, X, (Y i).θA, (Y i).ω⟩ : MixedCoordinates K r) ∧ MixedCoordsHomogeneous F.G (⟨M, E, X, (Y i).θB, (Y i).ω⟩ : MixedCoordinates K r)
  T_hom : ∃ l, T ∈ F.G.pc l
  X_wt : ∃ (w : Fin r → Fin j → ℤ) (s : Fin r → Fin j), (∀ i, X i ∈ F.G.pc (w i)) ∧
    ∀ i i', w i (s i') = if i = i' then 1 else 0
  X_unit : ∀ R ∈ F.X, IsUnitIn R T → ∀ i, IsUnitIn R (X i)
  t0 : ∀ i, (Y i).TranslationAtZeroEqId
  add : ∀ i, (Y i).TranslationAdditive
  translation_fixes_monomialCoords : ∀ i, (Y i).FixesMonomialCoords
  lc1 : ∀ i, (Y i).ResidueGenerated (Set.range (Y i).s)
  inv : ∀ i, ∃ sb' : Localization.Away (Y i).h →+* (Y i).A ⧸ Ideal.span {(⟨T, (Y i).T_mem⟩ : (Y i).A)},
    sb'.comp (Y i).baseMap = (Y i).secondSection ∧ ∀ c, sb' (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) (Y i).Esh)) =
      -(Y i).sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) (Y i).Esh))
  ovlA : ∀ i l, i ≠ l → ∀ R ∈ spec (Y i).A ∩ spec (Y l).A, ∀ hT : T ∈ R, ∃ (E' : Type u) (_ : CommRing E')
    (_ : Algebra (IntegralCoordinateRing k r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
    (∀ q, ∃ a : R, (a : K) = Sum.elim X (Y l).θA q ∧ σ (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = (Y i).θA m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ
  ovlB : ∀ i l, i ≠ l → ∀ R ∈ spec (Y i).A ∩ spec (Y l).A, ∀ hT : T ∈ R, ∃ (E' : Type u) (_ : CommRing E')
    (_ : Algebra (IntegralCoordinateRing k r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E') (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
    (∀ q, ∃ a : R, (a : K) = Sum.elim X (Y l).θB q ∧ σ (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
    ∀ m, ∃ a : R, (a : K) = (Y i).θB m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range σ
  addX : ∀ i l, i ≠ l → ∀ R ∈ spec (Y i).A ∩ spec (Y l).A, ∀ hT : T ∈ R, ∀ p : LocalPresentation k K,
    IsMixedTaylorPresentation (⟨M, E, X, (Y i).θA, (Y i).ω⟩ : MixedCoordinates K r) T p →
    ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing k r M) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing k r M) E')
      (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin p.N) E'),
      (∀ q, ∃ a : R, (a : K) = Sum.elim X (Y l).θB q ∧ tl (algebraMap (IntegralCoordinateRing k r M) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ a) ∧
      (∀ m, ∃ a : R, (a : K) = (Y l).θB m ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) a ∈ Set.range tl) ∧
      ∀ (a : R) (e : E') (ha : HasCoeffsIn (R : Set K) (p.τ a)), Ideal.Quotient.mk _ a = tl e →
        reductionModT R ⟨T, hT⟩ (p.τ a) ha = MvPowerSeries.map tl (Ψ e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
