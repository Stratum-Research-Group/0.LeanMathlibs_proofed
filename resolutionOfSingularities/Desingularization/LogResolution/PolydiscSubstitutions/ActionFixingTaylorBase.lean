import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PolydiscSubstitutions.TaylorCoordChange
import Desingularization.LogResolution.PolydiscSubstitutions.BaseSubfield
import Desingularization.LogResolution.PolydiscSubstitutions.EvalTsumSubst
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem existsActionFixingTaylorBase (hToDiscCoordinates : ExistsBaseSeriesCoordChange k p) (hA4 : OrthonormalFrameExtension k p) (hPB : ExistsNormalFormPBasis k p) : ExistsActionFixingTaylorBase k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hs Y hsF heF hkap W Z T hT g hg
  obtain ⟨χ, hχA, hχ⟩ := hToDiscCoordinates K P v G η n t s e' j hj hv hfr hs Y hsF heF hkap W Z
  have horth : Y.T.toUltrametricSetting.OrthonormalOverUnitBall :=
    (hA4 K P v G η hfr.vff hfr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n 0 (j + 1)
      (n - (j + 1)) Y.T).1
  obtain ⟨tt, htt, htay', hspan⟩ := hPB K P v G η n t s e' j hj hv hfr hs Y hsF heF hkap
  have hstZ : ∀ l, baseSeriesAtStart Z l = baseSeriesOfFlow (fun l' => map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))
      (fun l' => map (Z.E.i : P →+* Z.E.Q) (W.φ l')) χ l := fun l => hχ l _ rfl
  obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_coordChange_taylor_comp_isometry Z horth χ hχA hstZ tt htt htay' hspan (extensionId Z.E.Q Z.E.big) g hg
  have hid : ∀ F : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q,
      map ((extensionId (k := k) Z.E.Q Z.E.big).i : Z.E.Q →+* Z.E.Q) F = F := fun F => by ext; simp
  have hgid : ∀ F : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q,
      map ((g : Z.E.Q →+* Z.E.Q).comp ((extensionId (k := k) Z.E.Q Z.E.big).i : Z.E.Q →+* Z.E.Q)) F =
        map (g : Z.E.Q →+* Z.E.Q) F := fun F => rfl
  have hmem : ∀ x : T.KK, (x : Z.E.Q) ∈ Z.N := fun x => hT.KK ▸ x.2
  have htay : ∀ x : T.KK, T.taylor x = Z.taylor ⟨x, hmem x⟩ := fun x => hT.taylor_eq x _ rfl
  have hst : ∀ i, T.st i = baseSeriesAtStart Z i := by
    intro i
    rw [T.st_eq, htay, baseSeriesAtStart]
    have hu := hT.u i
    congr 2
    exact Subtype.ext hu
  refine ⟨τ, σ, h1, h2, h3, h4, fun h => ?_, fun i => ?_, fun x c hc hx => ?_⟩
  · rw [htay, ← hgid, h5 h _ rfl, hid]
  · have e : (T.st) = baseSeriesAtStart Z := funext hst
    rw [e, ← hgid, h6 i]
    congr 1
  · rw [htay, ← hgid]
    have := h7 ⟨x, hmem x⟩ c hc hx
    rw [hid] at this
    exact this

end
end Desingularization.LogResolution.ArtinSchreierFlows
