import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.Definitions
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
open IsLocalRing

universe u

section

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup {S : Type u} [CommRing S] (J : Ideal S) (t : S) : Prop :=
  ∀ j ∈ J, ∀ Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j), algebraMap S _ t ∈ Q.asIdeal →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q.asIdeal)
      (Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (Localization.AtPrime Q.asIdeal) (algebraMap S _ t)}) Fin.elim0

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup {S : Type u} [CommRing S] (J : Ideal S) (t : S) : Prop :=
  ∀ j ∈ J, ∀ Q : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j), algebraMap S _ t ∈ Q.asIdeal →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q.asIdeal)
      (Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) (Localization.AtPrime Q.asIdeal) (algebraMap S _ t)}) Fin.elim0

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsModuloSquare : Prop :=
  ∀ (R R' : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']
    [IsNoetherianRing R'] (t : R) (t' : R') (ψ : R ⧸ Ideal.span {t ^ 2} ≃+* R' ⧸ Ideal.span {t' ^ 2}),
    t ∈ maximalIdeal R → ψ (Ideal.Quotient.mk _ t) = Ideal.Quotient.mk _ t' → ringKrullDim R = ringKrullDim R' →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {t}) Fin.elim0 → _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {t'}) Fin.elim0

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.PolynomialDescent : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (σ : Type) [Fintype σ] (c : σ → R) (t : R),
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime ((maximalIdeal R).comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom))
      (Ideal.span {algebraMap (MvPolynomial σ R) (Localization.AtPrime
        ((maximalIdeal R).comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom)) (MvPolynomial.C t)})
      Fin.elim0 →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {t}) Fin.elim0

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.LaurentDescent : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) (t : R),
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime ((maximalIdeal R).comap
        (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1 : AddMonoidAlgebra R (Fin n →₀ ℤ) →ₐ[R] R).toRingHom))
      (Ideal.span {(algebraMap (AddMonoidAlgebra R (Fin n →₀ ℤ)) (Localization.AtPrime ((maximalIdeal R).comap
        (AddMonoidAlgebra.lift R R (Fin n →₀ ℤ) 1 : AddMonoidAlgebra R (Fin n →₀ ℤ) →ₐ[R] R).toRingHom))
        (AddMonoidAlgebra.single 0 t))})
      Fin.elim0 →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {t}) Fin.elim0

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalizedBlowupLaurentDescent : Prop :=
  ∀ (R₀ : Type u) [CommRing R₀] [IsNoetherianRing R₀] (n : ℕ) (J : Ideal R₀) (t : R₀),
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (J.map (algebraMap R₀ (AddMonoidAlgebra R₀ (Fin n →₀ ℤ))))
        (algebraMap R₀ (AddMonoidAlgebra R₀ (Fin n →₀ ℤ)) t) →
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J t

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.CompletionChartNormalCrossings : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (B₁ A₁ : Type u) [CommRing B₁] [CommRing A₁] [Algebra k B₁] [Algebra k A₁]
    (TB : B₁) (TA : A₁) (c : ℕ) (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁)),
    IsNoetherianRing A₁ → IsDomain A₁ → IsIntegrallyClosed A₁ → Algebra.FiniteType k A₁ → TA ∈ nonZeroDivisors A₁ →
    IsNoetherianRing B₁ → TB ∈ nonZeroDivisors B₁ →
    θ TB = algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) →
    (∀ n : ℕ, (∀ x : (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)), ∃ b : B₁, x - θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n}) ∧
      ∀ b : B₁, θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n} → b ∈ Ideal.span {TB ^ n}) →
    ∀ (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k) (k₀ : ℕ), (∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) →
    ∀       (JB : Ideal (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)))
      (JFF : Ideal A₁),
      algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB) ^ k₀ ∈ JB → TA ^ k₀ ∈ JFF →
      _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)) →
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)) →
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          _root_.Desingularization.FunctorialResolution.setNorm ξ (JB : Set _) = _root_.Desingularization.FunctorialResolution.setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _))) →
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JFF TA

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] (r q : ℕ) (e : Fin r → Fin q → ℤ)
    (I : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k R r)) : Prop :=
  ∀ (D : Type u) [CommRing D] (u : Fin q → Dˣ) (x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k R r →+* D),
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource x = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget x → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix x = Matrix.diagonal (fun i => ((∏ a, u a ^ e i a : Dˣ) : D)) →
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.IsPointOf I x

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.DiagonalTorusStability : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] (r q : ℕ) (e : Fin r → Fin q → ℤ)
    (I : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k R r)), _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus k R r q e I → _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus k R r q e (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k R r I)

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
