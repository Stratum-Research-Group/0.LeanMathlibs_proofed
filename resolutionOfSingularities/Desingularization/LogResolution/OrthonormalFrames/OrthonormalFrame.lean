import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.UniformizationStates.FrameMatrices
import Desingularization.LogResolution.OrthonormalFrames.GroundFrameFlagMatrix
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.ThickLocalUniformization

variable (p : ℕ)

noncomputable def evalMap {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf)
    (G : MvPowerSeries (Fin m) E) : Pf := Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι G)

def adjoinRangeClosure {E Pf : Type u} [NormedField E] [NormedField Pf] {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) : Set Pf :=
  closure (Subring.closure (Set.range ι ∪ Set.range x) : Set Pf)

def IsOrthonormalFrame {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [Field κ] (F : FFiniteGroundFrame p E κ)
    (ι : E →+* Pf) (x : Fin F.m → Pf) : Prop :=
  x ⟨0, F.m_pos⟩ = 1 ∧ (∀ l, ‖x l‖ ≤ 1) ∧ ∀ b : Fin F.m → E, ∀ l, ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖

def IsPIndependentOverClosure {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [Field κ] (F : FFiniteGroundFrame p E κ)
    (ι : E →+* Pf) (x : Fin F.m → Pf) : Prop :=
  ∀ c : (Fin F.j → Fin p) → (Fin F.mτ → Fin p) → Pf, (∀ I J, c I J ∈ adjoinRangeClosure ι x) →
    ∑ I, ∑ J, (∏ s, ι (F.u s) ^ (I s : ℕ)) * (∏ b, evalMap ι x (setYZero (F.ringPBasisSeries b)) ^ (J b : ℕ)) * c I J ^ p = 0 →
      ∀ I J, c I J = 0

def ExistsNormalFrameExtension : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FFiniteGroundFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf), Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) →
    (∀ y, ‖ι y‖ = ‖y‖) → IsOrthonormalFrame p F ι x → IsPIndependentOverClosure p F ι x → (∀ i, evalMap ι x (F.relationSeriesAtYZero i) = 0) →
    (∀ y ∈ adjoinRangeClosure ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalMap ι x c = y) →
    ∃ (F' : FFiniteGroundFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      (∀ l, x' (e l) = x l) ∧ IsOrthonormalFrame p F' ι x' ∧ IsPIndependentOverClosure p F' ι x' ∧ (∀ i, evalMap ι x' (F'.relationSeriesAtYZero i) = 0) ∧
      (∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalMap ι x' G = 0 ↔ F'.MemRelationIdealAtYZero G)) ∧
      F'.P = F.P ∧ F'.ρ = F.ρ ∧ F'.al = F.al ∧
      (∃ hj : F'.j = F.j, ∀ s, F'.u (Fin.cast hj.symm s) = F.u s) ∧
      (∃ h0 : F'.e0 = F.e0, ∀ i, F'.s0 (Fin.cast h0.symm i) = F.s0 i) ∧
      (∃ h1 : F'.e'' = F.e'', (∀ b, F'.ss (Fin.cast h1.symm b) = F.ss b) ∧
        ∀ b, F'.ssIdx (Fin.cast h1.symm b) = Sum.map e e1 (F.ssIdx b)) ∧
      (∃ hnt : F'.nt = F.nt, ∀ i, F'.tIdx (Fin.cast hnt.symm i) = e1 (F.tIdx i)) ∧
      e ⟨0, F.m_pos⟩ = ⟨0, F'.m_pos⟩ ∧
      (∀ l l', F'.M (e l) (e l') = F.M l l') ∧ (∀ l (l'' : Fin F'.m), l'' ∉ Set.range e → F'.M (e l) l'' = 0) ∧
      (∀ r l, F'.a (e1 r) (e l) = F.a r l) ∧ (∀ r (l'' : Fin F'.m), l'' ∉ Set.range e → F'.a (e1 r) l'' = 0) ∧
      (∃ hτ : F'.mτ = F.mτ, ∀ b, F'.Tpol (Fin.cast hτ.symm b) = MvPolynomial.rename (Sum.map e e1) (F.Tpol b)) ∧
      (∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i) ∧
      (∀ Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ,
        MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range F.f) ↔ Q ∈ Ideal.span (Set.range F'.f)) ∧
      ∀ i, evalMap ι x' (setYZero (generatorSeries F'.M F'.a i)) =
        ∑ s ∈ (ψ i).support, evalMap ι x (setYZero (F.alT (MvPolynomial.coeff s (ψ i)))) *
          s.prod fun j n => evalMap ι x (setYZero (generatorSeries F.M F.a j)) ^ n

end Desingularization.LogResolution.DeckTransformations.OrthonormalFrames

namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def FrameValuesProperties : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    (η : K →ₐ[k] P) (n n' j m : ℕ) (T : SettingWithHull p η n n' j m) (F : OrthonormalFlagFrame T.toUltrametricSetting),
    IsOrthonormalFrame p (fFiniteGroundFrame F) T.K'.subtype F.x ∧ IsPIndependentOverClosure p (fFiniteGroundFrame F) T.K'.subtype F.x ∧
    (∀ i, evalMap T.K'.subtype F.x ((fFiniteGroundFrame F).relationSeriesAtYZero i) = 0) ∧
    (∀ y ∈ adjoinRangeClosure T.K'.subtype F.x, ∃ c : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧
      evalMap T.K'.subtype F.x c = y) ∧
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield T.K') ∧
    ∀ c : T.an.kst, evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).alT c)) = η (c : K)

end Desingularization.LogResolution.DeckTransformations.OrthonormalFrames
