import Desingularization.LogResolution.OrthonormalFrames.AlgEquivOfDistLtOne
import Desingularization.LogResolution.ContractionFlows.JacobianChainRule
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.PointEmbeddingRangeCard
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem exists_countable_set_of_conj_expansion [Fact p.Prime] [CharP k p] [PerfectField k] [CharP P p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFH : FiberSystems.FiberSystemHomogeneous k)
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hSmallEmbExtendsToRingEquiv : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    {v : Valuation K ℝ≥0} (hv : ∀ g, ‖ι g‖ = v g) {G : GroundField p K v} {s e' : ℕ} (hfr : ValuedPBasisFrame k p v G t s e')
    (Y : TaylorData L) (H : PolydiscHull L.η ⊤ (baseSubfield k t j) (n - j))
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) (hOv : IsHullOver H Ψ)
    (hPo : IsUniversalPolydisc L.η ⊤ (baseSubfield k t j) Ψ) (E' : BigIsometricExtension k E.Q) :
    ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E'.Q,
      Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E'.i (L.η h)) Q → (∀ h ∈ baseSubfield k t j, Q h = E'.i (L.η h)) → ∃ Q' ∈ S,
        ∃ g : E'.Q ≃ₐ[k] E'.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E'.i (L.η h)) = Q' h) ∧
          ∃ z : Fin (n - j) → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧
            ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E'.i : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩))) := by
  classical
  have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set i' : E.Q →ₐ[k] E'.Q := E'.i
  set η' : K →ₐ[k] E'.Q := i'.comp L.η
  have hη' : ∀ g, ‖η' g‖ = v g := fun g => by
    show ‖E'.i (L.η g)‖ = _; rw [E'.iso, Y.iso]; exact hv g
  set Φ' : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q := (Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.seriesMapAlgHom i').comp Y.Φ
  have hVC' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η' Φ' := Desingularization.LogResolution.DeckTransformations.TaylorCoordinates.isVirtualCoordinates_comp_of_norm_eq Y.vc i' E'.iso
  have hD := ((hD0 K v (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField hfr E'.big η' hη') (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hfr) n t
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) E'.Q E'.big η' hη').2 Φ' hVC').1
  set Zb : Set (Fin j → E'.Q) := {b | InOpenUnitPolydisc b ∧ ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum b (map (i' : E.Q →+* E'.Q) (baseMap Y.S hj l)) =
    i' (L.η (t (Fin.castLE hj l)))}
  have hZb : Zb.Countable := by
    obtain ⟨-, y, hy, -⟩ := hSep K n j Y.S.a t Y.S.M Y.S.base_mem (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) Y.S.pow_mem
    have hJ := Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.hasConstantNorm_jacobian_baseMap hVC hFH Y.S hj E.big
      (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding.cardLtResidueField_range_pointEmbedding Y) y hy
    have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun l => map (i' : E.Q →+* E'.Q) (baseMap Y.S hj l)) := by
      rw [Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.jacobian_map]; exact hasConstantNorm_map _ E'.iso hJ
    exact countable_fiber_of_hasConstantNorm_jacobian E'.big hFZ _ (fun l => ⟨‖L.η (baseElement Y l)‖, fun J => by
      rw [coeff_map]; show ‖E'.i _‖ ≤ _; rw [E'.iso]; exact Y.S.vc.contr (baseElement Y l) _⟩) hJ' _
  let Good : (Fin j → E'.Q) → Prop := fun b => ∃ Q : K →ₐ[k] E'.Q, (Desingularization.NonarchimedeanAnalysis.DistLtOne (η' : K → E'.Q) Q ∧
    ∀ h ∈ baseSubfield k t j, Q h = η' h) ∧ ∃ a : Fin n → E'.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ (∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ' h)) ∧
      ∀ l : Fin j, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i' : E.Q →+* E'.Q) (modelCoords Y (Fin.castLE hj l))) = b l
  let Rep : (Fin j → E'.Q) → (K →ₐ[k] E'.Q) := fun b => if hb : Good b then hb.choose else η'
  refine ⟨Rep '' Zb, hZb.image Rep, fun Q hnear hBj => ?_⟩
  obtain ⟨a, ⟨ha, hQa⟩, -⟩ := hD Q hnear
  have hQa' : ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) := hQa
  obtain ⟨hxI, hQx⟩ := inOpenUnitPolydisc_modelCoords_and_eq_evalTsum hroot Y E' Q a ha hQa'
  set x : Fin n → E'.Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m))
  set b : Fin j → E'.Q := fun l => x (Fin.castLE hj l)
  have hbZ : b ∈ Zb := by
    refine ⟨fun l => hxI _, fun l => ?_⟩
    have e := hQx (baseElement Y l)
    rw [state_seriesMap_baseElement, map_baseToAll, Desingularization.LogResolution.AnalyticFrames.FiberAtZero.evalTsum_baseToAll] at e
    rw [← hBj (t (Fin.castLE hj l)) (IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj l, l.2, rfl⟩)]
    exact e.symm
  have hgood : Good b := ⟨Q, ⟨hnear, hBj⟩, a, ha, hQa, fun l => rfl⟩
  have hRep : Rep b = hgood.choose := dif_pos hgood
  obtain ⟨⟨hnear', -⟩, a', ha', hQa'', hb'⟩ := hgood.choose_spec
  set Q' := hgood.choose
  obtain ⟨hx'I, hQx'⟩ := inOpenUnitPolydisc_modelCoords_and_eq_evalTsum hroot Y E' Q' a' ha' hQa''
  have hxx : ∀ m : Fin n, (m : ℕ) < j → x m = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (modelCoords Y m)) := by
    intro m hm
    have e := hb' ⟨m, hm⟩
    have : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
    rw [this] at e
    rw [e]
    show x m = x (Fin.castLE hj ⟨m, hm⟩)
    rw [this]
  obtain ⟨g, hgG, hgn, hgQ⟩ := exists_algEquiv_of_distLtOne hSmallEmbExtendsToRingEquiv E' η' Q' hnear'
  obtain ⟨z, hz, hQz⟩ := exists_inOpenUnitPolydisc_eq_expansion_of_agree Y H Ψ hOv hPo E' Q Q' x _ hxI hx'I hQx hQx' hxx g hgn hgQ
  exact ⟨Q', ⟨b, hbZ, hRep⟩, g, hgG, hgQ, z, hz, hQz⟩

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates
