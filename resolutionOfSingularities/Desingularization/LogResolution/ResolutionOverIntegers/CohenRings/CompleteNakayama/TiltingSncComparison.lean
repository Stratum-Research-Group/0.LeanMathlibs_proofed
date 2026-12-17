import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormFunctionTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompleteSeminormUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal

universe u

def CompleteNakayamaFiniteness : Prop :=
  ∀ (A A' : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing A'] [IsLocalRing A']
    [IsNoetherianRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')],
    IsAdicComplete (maximalIdeal A) A → IsAdicComplete (maximalIdeal A') A' →
    (∃ k : ℕ, maximalIdeal A' ^ k ≤ (maximalIdeal A).map (algebraMap A A')) →
    (ResidueField.map (algebraMap A A')).Finite →
    Module.Finite A A'

def KrullDimEqQuotientSpanSingletonAddOne : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (x : A), x ≠ 0 →
    x ∈ maximalIdeal A → ringKrullDim A = ringKrullDim (A ⧸ Ideal.span {x}) + 1

def InjectiveOfFiniteEqKrullDim : Prop :=
  ∀ (A A' : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [CommRing A'] [IsDomain A']
    [Algebra A A'] [Module.Finite A A'], ringKrullDim A' = ringKrullDim A → Function.Injective (algebraMap A A')

def IsSeparableOfPBasisJacobianDetNeZero (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K' L' : Type u) [Field K'] [Field L'] [CharP L' p] [Algebra K' L'] [FiniteDimensional K' L']
    (d : ℕ) (t' : Fin d → L'), IsPBasisOfRing p t' →
    ∀ (u : Fin d → K') (M : Matrix (Fin d) (Fin d) L'), M.det ≠ 0 →
      (∀ i, KaehlerDifferential.D ℤ L' (algebraMap K' L' (u i)) =
        ∑ k, M i k • KaehlerDifferential.D ℤ L' (t' k)) →
      Algebra.IsSeparable K' L'

def BijectiveOfFiniteSeparableUniqueEmbedding : Prop :=
  ∀ (A A' K' L' C : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [Algebra A A'] [Module.Finite A A'] [FaithfulSMul A A']
    [Field K'] [Algebra A K'] [IsFractionRing A K'] [Field L'] [Algebra A' L'] [IsFractionRing A' L']
    [Algebra K' L'] [Algebra A L'] [IsScalarTower A K' L'] [IsScalarTower A A' L'] [Algebra.IsSeparable K' L']
    [Field C] [IsAlgClosed C] [Algebra K' C] (VC : ValuationSubring C),
    (∀ x : A, algebraMap K' C (algebraMap A K' x) ∈ VC) →
    (∀ x ∈ maximalIdeal A, VC.valuation (algebraMap K' C (algebraMap A K' x)) < 1) →
    (∀ sg₁ sg₂ : L' →ₐ[K'] C,
      (∀ b : A', sg₁ (algebraMap A' L' b) ∈ VC) → (∀ b ∈ maximalIdeal A', VC.valuation (sg₁ (algebraMap A' L' b)) < 1) →
      (∀ b : A', sg₂ (algebraMap A' L' b) ∈ VC) → (∀ b ∈ maximalIdeal A', VC.valuation (sg₂ (algebraMap A' L' b)) < 1) →
      sg₁ = sg₂) →
    Function.Bijective (algebraMap A A')

def RegularMonomialDescendsAlongFlatLocal : Prop :=
  ∀ (O O' : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing O'] [IsLocalRing O']
    [IsNoetherianRing O'] [IsRegularLocalRing O'] [Algebra O O'] [Module.Flat O O'] [IsLocalHom (algebraMap O O')]
    (s : ℕ) (x' : Fin s → O') (α' : Fin s → ℕ) (π₀ : O),
    Ideal.map (algebraMap O O') (maximalIdeal O) = maximalIdeal O' →
    Function.Bijective (ResidueField.map (algebraMap O O')) →
    IsPartOfRegularSystemOfParameters x' → (∀ l, 1 ≤ α' l) →
    Ideal.span {algebraMap O O' π₀} = Ideal.span {∏ l, x' l ^ α' l} →
    (∀ P ∈ (Ideal.span {π₀}).minimalPrimes, (P.map (algebraMap O O')).IsRadical) →
    (∀ l l', (Ideal.span {x' l}).comap (algebraMap O O') = (Ideal.span {x' l'}).comap (algebraMap O O') → l = l') →
    IsRegularLocalRing O ∧ ∃ x0 : Fin s → O, IsPartOfRegularSystemOfParameters x0 ∧
      (∀ l, ∃ w : O', IsUnit w ∧ algebraMap O O' (x0 l) = x' l * w) ∧
      Ideal.span {π₀} = Ideal.span {∏ l, x0 l ^ α' l}

noncomputable def chartEquation {p n : ℕ} {S' : Type u} [CommRing S'] (C' : StrictLogChart p n S') (g : S') : S' := (p : S') - C'.monomial * g

def ChartEquationQuotientIsRegularComplete (p : ℕ) [Fact p.Prime] : Prop :=
  KunzRegularity.{u} p →
  ∀ (n : ℕ) (S' : Type u) [CommRing S'] (C' : StrictLogChart p n S') (g : S') (z : Ideal S') [z.IsPrime],
    (p : S') ∈ z → C'.monomial ∈ z →
    IsNoetherianRing (S' ⧸ Ideal.span {chartEquation C' g}) ∧
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {chartEquation C' g}) C'.monomial}) (S' ⧸ Ideal.span {chartEquation C' g}) ∧
    ∃ hz : (z.map (Ideal.Quotient.mk (Ideal.span {chartEquation C' g}))).IsPrime,
      letI := hz
      IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {chartEquation C' g})))) ∧
      ∀ (s : ℕ) (ι : Fin s → Fin n), Function.Injective ι → (∀ k, ι k ∈ C'.xs ∧ C'.coord (ι k) ∈ z) →
        IsPartOfRegularSystemOfParameters (fun k => algebraMap (S' ⧸ Ideal.span {chartEquation C' g})
          (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {chartEquation C' g}))))
          (Ideal.Quotient.mk _ (C'.coord (ι k))))

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def MemSpanOfNormLeAtPoints (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (B : Type u) [CommRing B] [IsNoetherianRing B] (cc : Ideal B), (p : B) ∈ cc → IsAdicComplete cc B →
    ∀ [Algebra κ (B ⧸ cc)] [Algebra.EssFiniteType κ (B ⧸ cc)] (z : Ideal B) [z.IsPrime], cc ≤ z →
    IsDomain (Localization.AtPrime z) → IsIntegrallyClosed (Localization.AtPrime z) →
    ∀ f g : B, algebraMap B (Localization.AtPrime z) g ≠ 0 →
      (∀ (ξ : WittVector p O) (η : B →+* UntiltRing V ξ), IsDistinguished V ξ → (∀ b, b ∈ z ↔ untiltRingNorm V ξ (η b) < 1) →
        untiltRingNorm V ξ (η f) ≤ untiltRingNorm V ξ (η g)) →
      algebraMap B (Localization.AtPrime z) f ∈ Ideal.span {algebraMap B (Localization.AtPrime z) g}

def SncIffTiltSncOnChartOfBoundedSeminorms (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  BoundedSeminormsArePullbacks V κ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SncAtCenterIffTiltSncOnChart V Λ κ hB

def ExistsSncCoordsSameNormsOnChart (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety κ Kb jj) (red : Λ →+* κ) (D : DoubleChart p Λ K κ Kb)
    (T : Finset K) (Tb : Finset Kb),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → spec D.R ⊆ F.X → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → spec D.Rb ⊆ Fb.X → Function.Surjective red → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsReductionCompatible V red D →
    (∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}) →
    (∀ R ∈ spec D.R, IsSncAt (pullback F.X F.π) R) → (∀ R ∈ spec D.Rb, IsSncAt (pullback Fb.X Fb.π) R) →
    D.IsMatchedWithPolyCondition V t T Tb →
    ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb),
      D.Corresponds V P τP →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R' => spanIn R' (T : Set K))) P R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Tb : Set Kb))) τP Rb →
      (1 : K) ∉ pullback F.X F.π R → IsSncAt (pullback F.X F.π) R →
      ∃ (C : LogCoordinates R (pullback F.X F.π R)) (Cb : LogCoordinates Rb (pullback Fb.X Fb.π Rb)) (h : C.r = Cb.r),
        IsPositiveOrthant C ∧ IsPositiveOrthant Cb ∧
        ∀ (P' : UntiltPoint V Λ K t) (τP' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R' : Subalgebra Λ K) (Rb' : Subalgebra κ Kb), D.Corresponds V P' τP' →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R' => spanIn R' (T : Set K))) P' R' →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Tb : Set Kb))) τP' Rb' → R ≤ R' →
          ∀ i : Fin C.r, P'.seminorm ((C.e i : Kˣ) : K) = τP'.seminorm ((Cb.e (Fin.cast h i) : Kbˣ) : Kb)

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb] [Algebra κ Kb]
variable {m : ℕ} {t : Fin m → Λ}

def IsCoherentTiltPair {V : PerfectCompleteValuation p O} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) : Prop :=
  (∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb), D'.Corresponds V P τP →
    ((∃ j, D.IsChartLift V P j) ↔ (∃ τ, D.IsChartForm V τP τ))) ∧
  (∀ D ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb), D.Corresponds V P τP →
    ∀ (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb),
    IsOpenSubspace O' T.F.X → IsOpenSubspace Ob T.Fb.X → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn T.F.X P R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn T.Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
    ∃ D' ∈ T.ch, D'.Corresponds V P τP ∧ spec D'.R ⊆ O' ∧ spec D'.Rb ⊆ Ob)

def untiltTube {V : PerfectCompleteValuation p O} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (W : PointSpace Λ K) (R : Subalgebra Λ K) :
    Set (UntiltPoint V Λ K t) :=
  {P | Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn W P R ∧ ∃ w : LocalSeminorm Λ K, P.LiesOver w ∧ w ∈ T.F.tube T.F.X}

def tiltTube {V : PerfectCompleteValuation p O} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (W : PointSpace κ Kb) (R : Subalgebra κ Kb) :
    Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) :=
  {τP | Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn W τP R ∧ ∃ w : LocalSeminorm κ Kb, τP.LiesOver w ∧ w ∈ T.Fb.tube T.Fb.X}

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def InTiltUnitBall {V : PerfectCompleteValuation p O} {κ Kb : Type u} [CommRing κ] [Field Kb] [Algebra κ Kb] (π : IdealSheaf κ Kb) (Wb : PointSpace κ Kb)
    (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) : Prop :=
  ∃ R ∈ Wb, (∃ w : LocalSeminorm κ Kb, τ.LiesOver w ∧ w.IsCentredAt R) ∧ (∃ w : LocalSeminorm κ Kb, τ'.LiesOver w ∧ w.IsCentredAt R) ∧
    (∃ ϖ : O, V.v ϖ < 1 ∧ (∀ f ∈ π R, τ.seminorm f ≤ (V.v ϖ : ℝ) ∧ τ'.seminorm f ≤ (V.v ϖ : ℝ)) ∧
      ∀ f (h : f ∈ τ.R) (h' : f ∈ τ'.R), f ∈ R → (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm V (τ'.η ⟨f, h'⟩ - τ.η ⟨f, h⟩) : ℝ) ≤ (V.v ϖ : ℝ)) ∧
    ∀ m ∈ boundaryMonoid π R, ∀ (h : m ∈ τ.R) (h' : m ∈ τ'.R), (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fractionNorm V (τ'.η ⟨m, h'⟩ - τ.η ⟨m, h⟩) : ℝ) < τ.seminorm m

def SncAtCenterIffTiltSnc (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf κ Kb),
    IsCoherentTiltPair T → T.IsMatchedIdealPair O' Ob J Jb → T.IsConstantOnPolydiscs O' Ob J Jb →
    ∀ P τP R Rb, T.Corresponds P τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb →
      (1 : K) ∉ pullback T.F.X T.F.π R →
      (IsSncAt (pullback T.F.X T.F.π) R ↔ IsSncAt (pullback T.Fb.X T.Fb.π) Rb)

def ExistsSncCoordsSameNorms (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf κ Kb),
    IsCoherentTiltPair T → T.IsMatchedIdealPair O' Ob J Jb → T.IsConstantOnPolydiscs O' Ob J Jb →
    ∀ P τP R Rb, T.Corresponds P τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb →
      (1 : K) ∉ pullback T.F.X T.F.π R → IsSncAt (pullback T.F.X T.F.π) R →
      ∃ (C : LogCoordinates R (pullback T.F.X T.F.π R)) (Cb : LogCoordinates Rb (pullback T.Fb.X T.Fb.π Rb)) (h : C.r = Cb.r),
        IsPositiveOrthant C ∧ IsPositiveOrthant Cb ∧
        ∀ (P' : UntiltPoint V Λ K t) (τP' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R' : Subalgebra Λ K) (Rb' : Subalgebra κ Kb), T.Corresponds P' τP' →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup O' J) P' R' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP' Rb' → R ≤ R' →
          ∀ i : Fin C.r, P'.seminorm ((C.e i : Kˣ) : K) = τP'.seminorm ((Cb.e (Fin.cast h i) : Kbˣ) : Kb)

def IdealNormsOnUnitBallEqTilt (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J J' : IdealSheaf Λ K) (Jb Jb' : IdealSheaf κ Kb),
    IsCoherentTiltPair T → T.IsMatchedIdealPair O' Ob J Jb → T.IsConstantOnPolydiscs O' Ob J Jb → T.IsMatchedIdealPair O' Ob J' Jb' →
    ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R : Subalgebra Λ K),
      T.Corresponds P τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R → (1 : K) ∉ pullback T.F.X T.F.π R → IsSncAt (pullback T.F.X T.F.π) R →
      {r : ℝ | ∃ (Q : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Vp := V) (pullback T.F.X T.F.π) (normalizedBlowup O' J) P Q ∧
          Q.LiesOver w ∧ r = idealNorm O' J' w} =
        {r : ℝ | ∃ (τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (wb : LocalSeminorm κ Kb), InTiltUnitBall (V := V) (pullback T.Fb.X T.Fb.π) (normalizedBlowup Ob Jb) τP τ' ∧
          τ'.LiesOver wb ∧ r = idealNorm Ob Jb' wb}

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
