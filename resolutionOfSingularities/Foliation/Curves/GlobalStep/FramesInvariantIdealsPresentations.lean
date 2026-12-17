import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor
import Foliation.Curves.GlobalStep.DescentMovesStatements
import Foliation.Curves.GlobalStep.GradedVarietyWithBoundaryDefs

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasCoherentNonGoodLocus (D : Derivation k K K) (X : Model k K) : Prop :=
  IsNormalVariety X ∧ IsCoherentIdeal X (nonGoodLocusIdeal D X) ∧ (∀ R ∈ X, (¬ InLogCanonicalLocus k D R ↔ (1 : K) ∉ nonGoodLocusIdeal D X R)) ∧
    ∀ R ∈ X, ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ X ∧
      ∃ l : K, ∀ R' ∈ spec A, IsLocalGeneratorAt k D R' l

def nonGoodIdealPullback (D : Derivation k K K) (X : Model k K) : IdealSheaf k K := pullback X (nonGoodLocusIdeal D X)

def IsCosupportedInNonGoodLocus (D : Derivation k K K) (X V : Model k K) (c : IdealSheaf k K) : Prop :=
  IsCoherentIdeal V c ∧ IsCosupportedIn V c (nonGoodIdealPullback D X)

def preimageModel (S' S : Model k K) : Model k K := {R | R ∈ S' ∧ ∃ R₀ ∈ S, Dominates R R₀}

structure KummerChart (D : Derivation k K K) (X W V : Model k K) (L : Type u) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] where
  A : Subalgebra k K
  isChart : IsAffineChart A
  spec_subset : spec A ⊆ V
  l : K
  isGeneratorAt : ∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l
  m : ℕ
  m_pos : 0 < m
  G : K
  isDeltaLocalEquation : ∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G
  r : ℕ
  T : Fin r → K
  T_ne_zero : ∀ i, T i ≠ 0
  T_isUnit_off_nonGoodLocus : ∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E
  g : L
  t : Fin r → L
  g_pow : g ^ m = algebraMap K L G
  t_pow : ∀ i, t i ^ m = algebraMap K L (T i)
  adjoin_eq_top : IntermediateField.adjoin K (insert g (Set.range t)) = ⊤
  δ : Derivation k L L
  δ_eq : ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a)
  A' : Subalgebra k L
  A'_eq : (A' : Set L) = {x | IsIntegral A x}

def idealCarrier {L : Type u} [Field L] [Algebra k L] {B : Subalgebra k L} (I : Ideal B) : Set L :=
  Subtype.val '' (I : Set B)

def IsDerivationStable {L : Type u} [Field L] [Algebra k L] (δ : Derivation k L L) {B : Subalgebra k L} (I : Ideal B) : Prop :=
  ∀ x ∈ I, ∃ z ∈ I, (z : L) = δ (x : L)

def PowSameIntegralClosure {L : Type u} [Field L] [Algebra k L] (B : Subalgebra k L) (N : ℕ) (I J : Ideal B) : Prop :=
  Desingularization.LogRegularModels.integralClosureIdeal B (idealCarrier (I ^ N)) = Desingularization.LogRegularModels.integralClosureIdeal B (idealCarrier J)

namespace KummerChart
variable {D : Derivation k K K} {X W V : Model k K} {L : Type u} [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] (ch : KummerChart D X W V L)

def extendIdeal (c : IdealSheaf k K) : Ideal ch.A' :=
  Ideal.span {x | ∃ f ∈ sections ch.A c, (x : L) = algebraMap K L f}

def derivativeIdeal {r' : ℕ} (f : Fin r' → K) (n : ℕ) : Ideal ch.A' :=
  iteratedDerivationIdeal ch.A' ch.δ (fun i => algebraMap K L (f i)) n

def twistedDerivativeIdeal {r' : ℕ} (f : Fin r' → K) (i₀ : Fin ch.r) : Ideal ch.A' :=
  Ideal.span {x | ∃ (j : ℕ) (i : Fin r'), (x : L) = ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i))}

def derivativePowSet {r' : ℕ} (f : Fin r' → K) (n : ℕ) : Set K :=
  {x | ∃ j ≤ n, ∃ i : Fin r', algebraMap K L x = ((⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m}

def twistedDerivativePowSet {r' : ℕ} (f : Fin r' → K) (i₀ : Fin ch.r) : Set K :=
  {x | ∃ (j : ℕ) (i : Fin r'), algebraMap K L x = (ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L (f i))) ^ ch.m}

end KummerChart

def IsInvariantIdeal (D : Derivation k K K) (X W V : Model k K) (c : IdealSheaf k K) : Prop :=
  ∀ R ∈ V, ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
    (ch : KummerChart D X W V L), R ∈ spec ch.A ∧
      ∃ N : ℕ, 0 < N ∧ ∃ c' : Ideal ch.A', IsDerivationStable ch.δ c' ∧ PowSameIntegralClosure ch.A' N c' (ch.extendIdeal c)

def IsInvariantIdealExponentOne (D : Derivation k K K) (X W V : Model k K) (c : IdealSheaf k K) : Prop :=
  ∀ R ∈ V, ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
    (ch : KummerChart D X W V L), R ∈ spec ch.A ∧
      ∃ c' : Ideal ch.A', IsDerivationStable ch.δ c' ∧ PowSameIntegralClosure ch.A' 1 c' (ch.extendIdeal c)

def IsBlowupPreGood (D : Derivation k K K) (X W V : Model k K) (c : IdealSheaf k K) : Prop :=
  IsPreGood D X (normalizedBlowup W (extendByClosure V c)) (normalizedBlowup V c)

def IsBracketPowerFamily (D : Derivation k K K) (X W V : Model k K) (m : ℕ) (a : IdealSheaf k K) (aK : ℕ → IdealSheaf k K) : Prop :=
  ∀ n : ℕ, IsCoherentIdeal V (aK n) ∧ (∀ R ∈ V, powIdeal a m R ⊆ aK n R) ∧
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L), ch.m = m →
      ∀ (r' : ℕ) (f : Fin r' → K), IsGeneratedOn ch.A a (Set.range f) →
        (∀ R ∈ spec ch.A, aK n R = Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.derivativePowSet f n))) ∧ PowSameIntegralClosure ch.A' m (ch.derivativeIdeal f n) (ch.extendIdeal (aK n))

def IsTwistedBracketPower (D : Derivation k K K) (X W V : Model k K) (m : ℕ) (a Iτ aT : IdealSheaf k K) : Prop :=
  IsCoherentIdeal V aT ∧ (∀ R ∈ V, powIdeal a m R ⊆ aT R) ∧
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L), ch.m = m →
      ∀ i₀ : Fin ch.r, (∀ R ∈ spec ch.A, Iτ R = spanIn R {ch.T i₀}) →
      ∀ (r' : ℕ) (f : Fin r' → K), IsGeneratedOn ch.A a (Set.range f) →
        (∀ R ∈ spec ch.A, aT R = Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R (ch.twistedDerivativePowSet f i₀))) ∧
          PowSameIntegralClosure ch.A' m (ch.twistedDerivativeIdeal f i₀) (ch.extendIdeal aT)

def idealProdRange (I : ℕ → IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => oneIdeal
  | n + 1 => mulIdeal (idealProdRange I n) (I n)

def idealProdRangeErase (I : ℕ → IdealSheaf k K) (l : ℕ) : ℕ → IdealSheaf k K
  | 0 => oneIdeal
  | n + 1 => if n = l then idealProdRangeErase I l n else mulIdeal (idealProdRangeErase I l n) (I n)

def idealSumRange (F : ℕ → IdealSheaf k K) : ℕ → IdealSheaf k K
  | 0 => F 0
  | n + 1 => addIdeal (idealSumRange F n) (F (n + 1))

def bracketFamilyRepeatLast (aK : ℕ → IdealSheaf k K) (k₀ : ℕ) : ℕ → IdealSheaf k K :=
  fun j => if j = k₀ + 1 then aK k₀ else aK j

def bracketSumProdErase (aK : ℕ → IdealSheaf k K) (k₀ : ℕ) : IdealSheaf k K :=
  idealSumRange (fun l => mulIdeal (bracketFamilyRepeatLast aK k₀ (l + 1)) (idealProdRangeErase (bracketFamilyRepeatLast aK k₀) l (k₀ + 1))) k₀

def bracketInvariantIdeal (aK : ℕ → IdealSheaf k K) (k₀ : ℕ) : IdealSheaf k K :=
  mulIdeal (idealProdRange aK (k₀ + 1)) (bracketSumProdErase aK k₀)

def IsFrameSupportedIdeal (W : Model k K) (β J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ IsCosupportedIn W J β

def IsFrame (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) : Prop :=
  IsPrincipalizingBlowupModel D X W ∧ IsCoherentIdeal W β ∧ IsCosupportedIn W β (nonGoodIdealPullback D X) ∧ ∀ R ∈ W, radical R (β R) = β R

def IsFrameBlowupModel (W : Model k K) (β : IdealSheaf k K) (W' : Model k K) : Prop :=
  ∃ J : IdealSheaf k K, IsFrameSupportedIdeal W β J ∧ W' = normalizedBlowup W J

def analyticFrameSet (W : Model k K) (β : IdealSheaf k K) : Set (SeminormPoint k K) :=
  {w | (w.R ∈ W ∧ (1 : K) ∈ β w.R ∧ ∃ R ∈ W, w.HasCenter R) ∧ idealNorm W β w = Real.exp (-1)}

@[reducible] noncomputable def analyticFrameTopology (W : Model k K) (β : IdealSheaf k K) : TopologicalSpace (SeminormPoint k K) :=
  ⨅ J : {J : IdealSheaf k K // IsCoherentIdeal W J ∧ IsCosupportedIn W J β}, TopologicalSpace.induced (idealNorm W J.1) inferInstance

def AnalyticFrameLocus (W : Model k K) (β : IdealSheaf k K) : Type u := {w : SeminormPoint k K // w ∈ analyticFrameSet W β}

def AnalyticFrameLocus.pt {W : Model k K} {β : IdealSheaf k K} (w : AnalyticFrameLocus W β) : SeminormPoint k K := w.1

noncomputable instance instTopologicalSpaceAnalyticFrameLocus (W : Model k K) (β : IdealSheaf k K) : TopologicalSpace (AnalyticFrameLocus W β) :=
  TopologicalSpace.induced (fun w : AnalyticFrameLocus W β => w.pt) (analyticFrameTopology W β)

noncomputable def negLogIdealNorm (W : Model k K) (J : IdealSheaf k K) (w : SeminormPoint k K) : ℝ := - Real.log (idealNorm W J w)

noncomputable def negLogIdealNormOnLocus (W : Model k K) (β : IdealSheaf k K) (V : Model k K) (J : IdealSheaf k K) : AnalyticFrameLocus W β → ℝ :=
  fun w => negLogIdealNorm V J w.pt

noncomputable def rationalIdealFunctions (W : Model k K) (β : IdealSheaf k K) : Submodule ℚ (AnalyticFrameLocus W β → ℝ) :=
  Submodule.span ℚ {ψ | ∃ J : IdealSheaf k K, IsFrameSupportedIdeal W β J ∧ ψ = negLogIdealNormOnLocus W β W J}

def tube (W : Model k K) (β : IdealSheaf k K) (S : Model k K) : Set (AnalyticFrameLocus W β) :=
  {w | ∃ R ∈ S, w.pt.HasCenter R}

def IsDivisorialPoint (w : SeminormPoint k K) : Prop :=
  w.R = ⊤ ∧ ∃ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ ∧ ∃ t : ℝ, 0 < t ∧
    ∀ f : K, f ≠ 0 → w.v f = Real.exp (-(t * ((WithTop.untopD (0 : ℤ) (μ f) : ℤ) : ℝ)))

structure IdealQuotientPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] where
  J₁ : IdealSheaf k K
  J₂ : IdealSheaf k K
  N : ℕ

namespace IdealQuotientPresentation
variable {W : Model k K} {β : IdealSheaf k K}

def IsFrameSupported (p : IdealQuotientPresentation k K) (W : Model k K) (β : IdealSheaf k K) : Prop :=
  IsFrameSupportedIdeal W β p.J₁ ∧ IsFrameSupportedIdeal W β p.J₂ ∧ 0 < p.N

noncomputable def toFun (p : IdealQuotientPresentation k K) (W : Model k K) (β : IdealSheaf k K) : AnalyticFrameLocus W β → ℝ :=
  fun w => (negLogIdealNorm W p.J₁ w.pt - negLogIdealNorm W p.J₂ w.pt) / p.N

def neg (p : IdealQuotientPresentation k K) : IdealQuotientPresentation k K := ⟨p.J₂, p.J₁, p.N⟩

def minZero (p : IdealQuotientPresentation k K) : IdealQuotientPresentation k K := ⟨addIdeal p.J₁ p.J₂, p.J₂, p.N⟩

def minPair (p p' : IdealQuotientPresentation k K) : IdealQuotientPresentation k K :=
  ⟨addIdeal (mulIdeal p.J₁ p'.J₂) (mulIdeal p.J₂ p'.J₁), mulIdeal p.J₂ p'.J₂, p.N⟩

end IdealQuotientPresentation

def frameIdealPresentation (β : IdealSheaf k K) : IdealQuotientPresentation k K := ⟨β, oneIdeal, 1⟩

def SeesPresentation (W : Model k K) (β : IdealSheaf k K) (V : Model k K) (p : IdealQuotientPresentation k K) : Prop :=
  p.IsFrameSupported W β ∧ ∀ R ∈ V, IsPrincipalAt (pullback W p.J₁) R ∧ IsPrincipalAt (pullback W p.J₂) R

def SeesPresentationStrongly (W : Model k K) (β : IdealSheaf k K) (V : Model k K) (p p' : IdealQuotientPresentation k K) : Prop :=
  SeesPresentation W β V p ∧ SeesPresentation W β V p' ∧ p'.toFun W β = fun w => min (p.toFun W β w) 0

def IsPresentationLocalEquation (W : Model k K) (p : IdealQuotientPresentation k K) (R : Subalgebra k K) (q : K) : Prop :=
  ∃ e₁ e₂ : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ pullback W p.J₁ R = spanIn R {e₁} ∧ pullback W p.J₂ R = spanIn R {e₂} ∧ q = e₁ / e₂

def effectiveLocus (W : Model k K) (p : IdealQuotientPresentation k K) (V : Model k K) : Model k K :=
  {R | R ∈ V ∧ ∃ q : K, IsPresentationLocalEquation W p R q ∧ q ∈ R}

def IsPreGoodStructureNear (D : Derivation k K K) (X W : Model k K) (β : IdealSheaf k K) (Kc : Set (AnalyticFrameLocus W β)) (W' V : Model k K) : Prop :=
  IsFrameBlowupModel W β W' ∧ IsPreGood D X W' V ∧ tube W β V ∈ nhdsSet Kc

def joinOpen (W : Model k K) (J₀ J₁ : IdealSheaf k K) (V₀ V₁ : Model k K) : Model k K :=
  {R | R ∈ normalizedBlowup W (mulIdeal J₀ J₁) ∧ (∃ R₀ ∈ V₀, Dominates R R₀) ∧ ∃ R₁ ∈ V₁, Dominates R R₁}

def deltaComparisonIdeal (D : Derivation k K K) (X W : Model k K) (β J₀ J₁ : IdealSheaf k K) (V₀ V₁ : Model k K) (m C₀ : ℕ) : IdealSheaf k K :=
  fun R => spanIn R {x | ∃ b ∈ powIdeal (pullback W β) C₀ R, ∃ R₀ ∈ V₀, Dominates R R₀ ∧ ∃ R₁ ∈ V₁, Dominates R R₁ ∧
    ∃ G₀ G₁ : K, IsDeltaLocalEquation D X (normalizedBlowup W J₀) m R₀ G₀ ∧ IsDeltaLocalEquation D X (normalizedBlowup W J₁) m R₁ G₁ ∧
      (x = b ∨ x = b * (G₁ / G₀))}

theorem ofVariety_L_eq_analyticFrameSet (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) :
    (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints = analyticFrameSet W β := rfl

theorem ofVariety_top_eq_analyticFrameTopology (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) :
    (GradedVarietyWithBoundary.ofVariety W hW β hβ).normTopology = analyticFrameTopology W β := rfl

theorem image_pt_tube_eq (W : Model k K) (β : IdealSheaf k K) (S : Model k K) :
    AnalyticFrameLocus.pt '' tube W β S = analyticFrameSet W β ∩ {w | ∃ R ∈ S, w.HasCenter R} := by
  ext w; constructor
  · rintro ⟨w', hw', rfl⟩; exact ⟨w'.2, hw'⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1⟩, h2, rfl⟩

end

end Foliation.Curves.GlobalStep
