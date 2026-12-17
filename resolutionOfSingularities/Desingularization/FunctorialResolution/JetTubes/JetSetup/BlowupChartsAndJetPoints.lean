import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

noncomputable section

def setNorm {k R : Type u} [Field k] [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ]
    (z : R →ₐ[k] HahnRing κ) (S : Set R) : ℝ :=
  sSup ((fun a => hahnNorm (z a)) '' S)

open Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.SemistableReduction.BallPresentations in
def ChartActionPreservesHeight : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r L : ℕ) (ρ : LinearRepresentationData k r L) (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K (r + 2)) (ι : Type) [Fintype ι] (A : ι → Subalgebra k K) (Λ : Type) [Fintype Λ]
    (ci cj : Λ → ι) (h : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (T : K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
    IsRationalAction ρ α → IsChartCover α A ci cj h →
    (∀ i, _root_.Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) → (∀ R ∈ F.X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)) → F.IsAdmissibleIdeal F.X J →
    (∀ i, T ∈ A i) →
    α T = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) T * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (MvPolynomial.X Coordinate.firstTorus) →
    (∀ w, ∀ f ∈ globalSections J (A (cj w)),
      α f ∈ _root_.Desingularization.LogRegularModels.spanIn (localizedCoordinateRing r L (A (ci w)) (h w)) (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) '' globalSections J (A (ci w)))) →
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ (w : Λ) (y : A (ci w) →ₐ[k] HahnRing κ) (ev : localizedCoordinateRing r L (A (ci w)) (h w) →ₐ[k] HahnRing κ)
      (z : A (cj w) →ₐ[k] HahnRing κ) (hT : T ∈ A (ci w)),
      0 < hahnNorm (y ⟨T, hT⟩) → hahnNorm (y ⟨T, hT⟩) < 1 →
      (∀ (a : A (ci w)) (ha : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a ∈ localizedCoordinateRing r L (A (ci w)) (h w)), ev ⟨_, ha⟩ = y a) →
      (∀ (f : A (cj w)) (hf : α f ∈ localizedCoordinateRing r L (A (ci w)) (h w)), z f = ev ⟨_, hf⟩) →
      setNorm z {f : A (cj w) | (f : K) ∈ globalSections J (A (cj w))} = setNorm y {a : A (ci w) | (a : K) ∈ globalSections J (A (ci w))}

end

end Desingularization.FunctorialResolution

namespace Desingularization.FunctorialResolution.JetTubes.JetSetup

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {κ : Type u} [Field κ] [Algebra k κ]

def sectionAt (P : Q.FibrePoint (HahnRing κ)) : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ :=
  P.eval.comp ((algebraMap A Q.bigradedAlgebra).comp S.jetLift.toRingHom)

def jetVectorAt (P : Q.FibrePoint (HahnRing κ)) : Fin S.jetData.rank → HahnRing κ := fun j => S.formalPointCoordinates P (Sum.inl j)

def kappaCoordinatesAt (P : Q.FibrePoint (HahnRing κ)) : Fin S.L → HahnRing κ :=
  fun i => MvPolynomial.eval₂ (S.sectionAt P) (fun ij => if ij.1 = ij.2 then 1 else 0) (S.κ i)

def basePointCoordinates (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → HahnRing κ :=
  Sum.elim (S.kappaCoordinatesAt P) (Sum.elim (fun _ => t) (S.jetVectorAt P))

def IsGoodPoint (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) : Prop :=
  (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧ P.HasParameter t ∧
    IsUnit (S.sectionAt P S.f) ∧ 0 < hahnNorm t ∧ hahnNorm t < 1

def CloseJetPointsSameOrbit : Prop :=
  ∀ (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (P : Q.FibrePoint (HahnRing κ)), S.IsGoodPoint P (S.tValue ξ) →
    S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) ≤ hahnNorm (S.tValue ξ) ^ S.M →
    ∃ (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ),
      S.pointValues ξ = S.actOnPoint g₀ 1 v t₁ tx (S.basePointCoordinates P (S.tValue ξ))

def ScaledPointsSameOrbit : Prop :=
  ∀ (P P' : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (a b : (HahnRing κ)ˣ), S.IsGoodPoint P t →
    (∀ x : A, P'.eval (algebraMap A Q.bigradedAlgebra x) = P.eval (algebraMap A Q.bigradedAlgebra x)) →
    (∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν), P'.eval (Q.generator hx) = (a : HahnRing κ) ^ ν.1 * (b : HahnRing κ) ^ ν.2 * P.eval (Q.generator hx)) →
    S.IsGoodPoint P' ((a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t) →
    ∃ (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ),
      S.basePointCoordinates P' ((a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t) = S.actOnPoint g₀ u v t₁ tx (S.basePointCoordinates P t)

def GroupoidRelatedPointsSameOrbit : Prop :=
  ∀ (P P' : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (ε : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* HahnRing κ), S.IsGoodPoint P t → S.IsGoodPoint P' t →
    IsPointOf (separablePart k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal) ε → pointSource ε = S.sectionAt P → IsUnit (pointTarget ε S.f) →
    (∀ c, pointTarget ε c - S.sectionAt P' c ∈ Ideal.span {t ^ m}) →
    (∀ j, S.jetVectorAt P j - ∑ s, S.jetVectorAt P' s * pointMatrix ε s j ∈ Ideal.span {t ^ m}) →
    ∃ (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ),
      S.basePointCoordinates P t = S.actOnPoint g₀ 1 v t₁ tx (S.basePointCoordinates P' t)

end

end Desingularization.FunctorialResolution.JetTubes.JetSetup

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

noncomputable section

def normalizedBlowupChart {S : Type u} [CommRing S] (J : Ideal S) (j : S) : Subalgebra S (Localization.Away j) :=
  (integralClosure (blowupChart J j) (Localization.Away j)).restrictScalars S

def NormalizedBlowupRegularOver {S : Type u} [CommRing S] (J : Ideal S) (t : S) : Prop :=
  ∀ j ∈ J, ∀ Qp : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j), algebraMap S _ t ∈ Qp.asIdeal →
    IsRegularLocalRing (Localization.AtPrime Qp.asIdeal)

def RegularityAlongAdicApproximation : Prop :=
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
      RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)) →
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] HahnRing κ)
          (ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          setNorm ξ (JB : Set _) = setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _))) →
      NormalizedBlowupRegularOver JFF TA

end

end Desingularization.FunctorialResolution
