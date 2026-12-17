import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductTiltInvertibleIdealRoot
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltWithProductCharts (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (red : Λ →+* kb) (K : Type u) [Field K] [Algebra Λ K] (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) where
  Kh : Type u
  instFieldUntiltField : Field Kh
  instAlgebraUntiltField : Algebra Λ Kh
  Kb : Type u
  instFieldTiltField : Field Kb
  instAlgebraTiltField : Algebra kb Kb
  ι : K →ₐ[Λ] Kh
  instAlgebraFunctionFieldUntiltField : Algebra K Kh
  tower : IsScalarTower Λ K Kh
  r : ℕ
  α : Fin r → ℕ
  X : Fin r → Kh
  Xb : Fin r → Kb
  T : CoherentTiltPair V Λ Kh kb Kb (jj + r)
  AA : Subalgebra Λ Kh
  AAb : Subalgebra kb Kb
  κ : (AA ⧸ Ideal.span {a : AA | (a : Kh) = ∏ i, X i ^ α i}) ≃+*
    (AAb ⧸ Ideal.span {b : AAb | (b : Kb) = ∏ i, Xb i ^ α i})
  clauses : (∀ x : K, algebraMap K Kh x = ι x) ∧ T.red = red ∧
        (∀ R ∈ T.F.X, ∃ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) ∧
        (∀ R₀ ∈ F.X, ∃ R ∈ T.F.X, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) ∧
        (∀ i, 1 ≤ α i) ∧
        (∀ R ∈ T.F.X, pullback T.F.X T.F.π R = spanIn R {∏ i, X i ^ α i}) ∧
        (∀ R ∈ T.Fb.X, pullback T.Fb.X T.Fb.π R = spanIn R {∏ i, Xb i ^ α i}) ∧
        (∀ R ∈ T.F.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) →
          pullback T.F.X T.F.π R = spanIn R (ι '' pullback F.X F.π R₀)) ∧
        (∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → ι x ∈ T.F.G.pc (extendWeight jj r l)) ∧
        (∀ i, X i ∈ T.F.G.pc (torusWeight jj r i) ∧ Xb i ∈ T.Fb.G.pc (torusWeight jj r i)) ∧
        (∀ D ∈ T.ch, ∃ (e : Fin r ↪ Fin D.n) (x : Fin D.n → D.R) (xb : Fin D.n → D.Rb),
          Function.Bijective D.ι ∧ Function.Bijective D.ιb ∧ D.algΛ.FiniteType ∧ D.C.xs = Finset.univ.map e ∧
          (∀ l, D.ι (x l) = Ideal.Quotient.mk _ (D.C.coord l) ∧ D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l)) ∧
          (∀ i, ((x (e i) : Kh)) = X i ∧ ((xb (e i) : Kb)) = Xb i ∧ D.C.α (e i) = α i) ∧
          (∀ l, ∃ g, (x l : Kh) ∈ T.F.G.pc g ∧ (xb l : Kb) ∈ T.Fb.G.pc g) ∧
          (MvPolynomial.aeval (R := kb) xb).toRingHom.FormallyEtale ∧
          (MvPolynomial.aeval (R := kb) xb).toRingHom.FiniteType) ∧
        (∀ (Tm : IdealSheaf Λ K) (r₀ : ℕ), 0 < r₀ →
          (∀ R ∈ F.X, ∃ t, Tm R = spanIn R {t} ∧ pullback F.X F.π R = spanIn R {t ^ r₀}) →
          ∃ γ : Fin r → ℕ, (∀ i, α i = r₀ * γ i) ∧
            ∀ R' ∈ T.F.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R') → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') →
              ∀ t, Tm R₀ = spanIn R₀ {t} → ∃ u, IsUnitIn R' u ∧ ι t = u * ∏ i, X i ^ γ i) ∧
        IsNormalAffineChart AA ∧ T.F.G.IsHomogeneous AA ∧ T.F.X = spec AA ∧ IsNormalAffineChart AAb ∧ T.Fb.G.IsHomogeneous AAb ∧ T.Fb.X = spec AAb ∧
        (∀ i, X i ∈ AA ∧ Xb i ∈ AAb) ∧
        (∀ D ∈ T.ch, ∃ (g : AA) (hb : AAb), (g : Kh) ≠ 0 ∧ (hb : Kb) ≠ 0 ∧
          D.R = adjoinInverse AA (g : Kh) ∧ D.Rb = adjoinInverse AAb (hb : Kb) ∧ κ (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) ∧
        (∀ g (a : AA), (a : Kh) ∈ T.F.G.pc g → ∃ b : AAb, (b : Kb) ∈ T.Fb.G.pc g ∧
          κ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
        (∀ g (b : AAb), (b : Kb) ∈ T.Fb.G.pc g → ∃ a : AA, (a : Kh) ∈ T.F.G.pc g ∧
          κ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
        (∀ c : Λ, κ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap kb AAb (red c))) ∧
        (∀ i (a : AA) (b : AAb), (a : Kh) = X i → (b : Kb) = Xb i → κ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
        (∀ D ∈ T.ch, ∀ (a : AA) (b : AAb) (x : D.R) (xb : D.Rb) (s s' : D.S),
          κ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (x : Kh) = a → (xb : Kb) = b →
          D.ι x = Ideal.Quotient.mk _ s → D.ιb xb = Ideal.Quotient.mk _ s' →
          s - s' ∈ Ideal.span {(p : D.S), ∏ i, D.C.coord i ^ D.C.α i}) ∧
        (∀ R ∈ T.F.X, (1 : Kh) ∉ pullback T.F.X T.F.π R → ∃ D ∈ T.ch, R ∈ spec D.R ∧
          (∃ g : Kh, ∃ l, g ∈ AA ∧ g ∈ T.F.G.pc l ∧ g ≠ 0 ∧ D.R = adjoinInverse AA g) ∧
          (∃ hb : Kb, ∃ l, hb ∈ AAb ∧ hb ∈ T.Fb.G.pc l ∧ hb ≠ 0 ∧ D.Rb = adjoinInverse AAb hb) ∧ IsGradedDoubleChart T.toTiltPairWithChartBasis D) ∧
        (∀ R ∈ T.Fb.X, (1 : Kb) ∉ pullback T.Fb.X T.Fb.π R → ∃ D ∈ T.ch, R ∈ spec D.Rb ∧
          (∃ g : Kh, ∃ l, g ∈ AA ∧ g ∈ T.F.G.pc l ∧ g ≠ 0 ∧ D.R = adjoinInverse AA g) ∧
          (∃ hb : Kb, ∃ l, hb ∈ AAb ∧ hb ∈ T.Fb.G.pc l ∧ hb ≠ 0 ∧ D.Rb = adjoinInverse AAb hb) ∧ IsGradedDoubleChart T.toTiltPairWithChartBasis D) ∧
        (∀ D ∈ T.ch, IsProductOverSomeZariskiChart F T.F.G ι X D) ∧
        (∀ R ∈ T.F.X, (1 : Kh) ∉ pullback T.F.X T.F.π R → ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) →
          ∀ zc : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc → R₀ ∈ spec zc.A →
          ∀ O' : PointSpace Λ Kh, IsOpenSubspace O' T.F.X → T.F.G.IsCoveredByHomogeneousCharts O' → R ∈ O' →
          ∃ D ∈ T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ IsProductOverZariskiChart F T.F.G ι X D zc ∧
            (∃ g : Kh, ∃ l, g ∈ AA ∧ g ∈ T.F.G.pc l ∧ g ≠ 0 ∧ D.R = adjoinInverse AA g) ∧
            (∃ hb : Kb, ∃ l, hb ∈ AAb ∧ hb ∈ T.Fb.G.pc l ∧ hb ≠ 0 ∧ D.Rb = adjoinInverse AAb hb) ∧ IsGradedDoubleChart T.toTiltPairWithChartBasis D) ∧
        IsZariskiLocallyProduct F.X T.F.X ∧ HasGenericFibers F.X T.F.X ∧
        (∃ φ : (Fin jj → ℤ) →+ (Fin (jj + r) → ℤ), Function.Injective φ ∧ ∀ l, φ l = extendWeight jj r l) ∧
        HasLocalRetractions F T.F ι

attribute [instance] TiltWithProductCharts.instFieldUntiltField TiltWithProductCharts.instAlgebraUntiltField TiltWithProductCharts.instFieldTiltField TiltWithProductCharts.instAlgebraTiltField TiltWithProductCharts.instAlgebraFunctionFieldUntiltField TiltWithProductCharts.tower

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
