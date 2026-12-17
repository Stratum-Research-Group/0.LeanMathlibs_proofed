import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IdempotentPIndepValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEnlargementKernel
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizingFamily
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (p : ℕ)

def ExistsEnlargedNormalFrame : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf), Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) →
    (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → IsPIndependentOverClosure p F ι x → (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    (∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y) →
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      (∀ l, x' (e l) = x l) ∧ IsFrameValues p F' ι x' ∧ IsPIndependentOverClosure p F' ι x' ∧ (∀ i, evalFrame ι x' (F'.relationsAtZero i) = 0) ∧
      (∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalFrame ι x' G = 0 ↔ F'.MemIdealRelationsAtZeroWithUnit G)) ∧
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
      ∀ i, evalFrame ι x' (restrictYZero (frameLinearForms F'.M F'.a i)) =
        ∑ s ∈ (ψ i).support, evalFrame ι x (restrictYZero (F.alT (MvPolynomial.coeff s (ψ i)))) *
          s.prod fun j n => evalFrame ι x (restrictYZero (frameLinearForms F.M F.a j)) ^ n

namespace FrameEnlargementMatrix
open Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
variable {p}

theorem existsEnlargedNormalFrame_of_existsNormalizingFamily (hN : ExistsNormalizingFamily.{u} p) : ExistsEnlargedNormalFrame.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x hsc hι hfv hind h0 haff
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  obtain ⟨n, Q, hQ⟩ := hN E Pf κ F ι x hι hfv hind h0 haff
  obtain ⟨F', x', e, e1, ψ, hE, ind', hL⟩ := exists_frameEnlargement_forall_mem_list F ι hι x hsc hfv hind (List.ofFn Q)
  have h0' := evalFrame_relationsAtZero_eq_zero_of_frameEnlargement hE hι' hfv.2.1 h0
  refine ⟨F', x', e, e1, ψ, hE.xe, hE.fv, ind', h0', fun G hG => ⟨fun hev => ?_, fun hI => ?_⟩,
    hE.eP, hE.eρ, hE.eal, hE.ej, hE.es0, hE.ess, hE.ent, hE.ezero, hE.eM, hE.eM0, hE.ea, hE.ea0, hE.eτ, hE.ψX,
    hE.ideal, fun i => hE.val i⟩
  · exact hQ F' x' e e1 ψ hE (fun i => hL (Q i) (List.mem_ofFn.2 ⟨i, rfl⟩)) G hG hev
  · exact evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit F' ι x' hι' hE.fv h0' hI

end FrameEnlargementMatrix

theorem existsEnlargedNormalFrame (p : ℕ) : ExistsEnlargedNormalFrame.{u} p :=
  FrameEnlargementMatrix.existsEnlargedNormalFrame_of_existsNormalizingFamily fun _ _ _ _ _ _ _ _ _ _ _ F ι x hι hfv hind h0 hA => FrameEnlargementMatrix.exists_family_forall_frameEnlargement_kernel_le F ι x hι hfv hind h0 hA

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
