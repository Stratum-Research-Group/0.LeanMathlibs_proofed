import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ExistsRatFuncLiftOfFirstVar : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {s : ℕ}
  (v : Fin (s + 1) → K'), IsPurelyTranscendentalBy i v → ∃ i₁ : RatFunc K →ₐ[k] K', (∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) ∧
    i₁ RatFunc.X = v 0 ∧ IsPurelyTranscendentalBy i₁ (fun b : Fin s => v b.succ)

def VarsSnocOfIntermediateField : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (u : K') {j : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K), IsPurelyTranscendentalBy i ![u] → IsPurelyTranscendentalBy K₀.val χ →
  IsPurelyTranscendentalBy (K₀.map i).val (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u) ∧
    Algebra.trdeg k (K₀.map i) = Algebra.trdeg k K₀

def coordIndexAppendBoundary {r c d s r' c' d' s' e : ℕ} (hr : r' = r) (hs : s' = s + e) (hc : c' = c) (hd : d' = d) :
    Fin r ⊕ Fin c ⊕ Fin d ⊕ Fin s → Fin r' ⊕ Fin c' ⊕ Fin d' ⊕ Fin s' :=
  Sum.map (Fin.cast hr.symm) (Sum.map (Fin.cast hc.symm) (Sum.map (Fin.cast hd.symm) fun a => Fin.cast hs.symm (Fin.castAdd e a)))

def AdjoinVariablesPreservesCoordinateLine : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
  (C : FramedSemistableRing η) (C' : FramedSemistableRing η') (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') (hr : C'.r = C.r) (hs : C'.s = C.s + s)
  (hc : C'.c = C.c) (hd : C'.d = C.d), IsPurelyTranscendentalBy i v → (∀ a, C'.x a = i (C.x (Fin.cast hr a))) →
  (∀ a, C'.x' a = Fin.append (fun b => i (C.x' b)) v (Fin.cast hs a)) →
  (∀ a, C'.y a = i (C.y (Fin.cast hc a))) → (∀ a, C'.W a = i (C.W (Fin.cast hd a))) →
  ∀ (l : C.CoordIndex) (α : PowerSeriesHom vk K Unit) (α' : PowerSeriesHom vk K' Unit), C.IsCoordinateTranslation l α → IsExtensionFixing i v α α' →
    C'.IsCoordinateTranslation (coordIndexAppendBoundary hr hs hc hd l) α'

def ExistsCenterOfValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K) (A : Subalgebra vk.integer K), w.R = ⊤ → IsFractionSubalgebra A →
  (∀ f ∈ A, w.v f ≤ 1) → ∃ ξ ∈ spec A, w.HasCenter ξ

def AwayCoherentNormalLocalization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (z : Subalgebra vk.integer K) (f : K), IsPoint z → f ∈ z → f ≠ 0 →
  (∀ I J : Ideal (away z f), I.FG → J.FG → (I ⊓ J).FG ∧ (I.colon J).FG) ∧ IsNormal (away z f) ∧
    ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A (away z f)

def ScaledDeformationMapsCoeffsIntoNormalization : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ}
  (i : K →ₐ[k] K') (v : Fin s → K') (τ : PowerSeriesHom vk K σ) (τ' : PowerSeriesHom vk K' σ) (R : Subalgebra vk.integer K) (p h : K) (g : K')
  (E : Set K') (R' Z : Subalgebra vk.integer K'),
  IsPurelyTranscendentalBy i v → IsPoint R → IsDeformationMap τ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → p ∈ R → p ≠ 0 → h ∈ R → h ≠ 0 → MapsCoeffsInto (rescaleBy (fun _ => h) τ) (R : Set K) →
  ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) p →
  (∀ f d, coeff d (τ' (i f)) = g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f))) →
  (∀ b, ScalesByUnit ((⊥ : Subalgebra vk.integer K') : Set K') τ' (v b)) →
  E.Finite → Set.range v ⊆ E →
  (∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t) →
  IsPoint R' → R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))) →
  R' ≤ Z → (∃ A : Subalgebra vk.integer K', A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A Z) → IsNormal Z → g ∈ Z → (∀ f, IsUnitIn R' f → IsUnitIn Z f) →
  (∀ f ∈ R', HasCoeffsIn (Z : Set K') (τ' f)) ∧ ScalesByUnit (Z : Set K') τ' (i p * ∏ t, v t)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
