import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FunctionExistenceAtOrigin
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JacobianMap
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → series j P} {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

theorem countable_set [Fact p.Prime] [CharP k p] [CharP P p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hD0 : AdditiveCurves.InitialDatum k p) (hSep : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableIntermediate k p) (hVC : HullDynamics.valuationCompatibleFiber k p) (hFH : HullDynamics.fiberHom k)
    (hFZ : FiniteZeros.{u}) (hDenseOrbitProperty : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u})
    {v : Valuation K ℝ≥0} (hv : ∀ g, ‖ι g‖ = v g) {s : ℕ} (hfr : Frame k p v t s)
    (Y : TowerLayer L) (H : NormalHull L.η ⊤ (chartBasis k t j) (n - j))
    (Ψ : (⊤ : IntermediateField k K) →ₐ[k] series (n - j) E.Q) (hOv : LiesOver H Ψ)
    (hPo : PolynomialChartData L.η ⊤ (chartBasis k t j) Ψ) (E' : FieldExtensionData k E.Q) :
    ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧ ∀ Q : K →ₐ[k] E'.Q,
      IsNear (fun h => E'.i (L.η h)) Q → (∀ h ∈ chartBasis k t j, Q h = E'.i (L.η h)) → ∃ Q' ∈ S,
        ∃ g : E'.Q ≃ₐ[k] E'.Q, MemValueGroup g ∧ (∀ h, g (E'.i (L.η h)) = Q' h) ∧
          ∃ z : Fin (n - j) → E'.Q, IsInDomain z ∧
            ∀ h : K, Q h = g (evalAt z (map (E'.i : E.Q →+* E'.Q) (H.ex ⟨h, trivial⟩))) := by
  classical
  have : CompleteSpace E'.Q := completeSpace_of_sphericallyComplete E'.big.sph
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set i' : E.Q →ₐ[k] E'.Q := E'.i
  set η' : K →ₐ[k] E'.Q := i'.comp L.η
  have hη' : ∀ g, ‖η' g‖ = v g := fun g => by
    show ‖E'.i (L.η g)‖ = _; rw [E'.iso, Y.iso]; exact hv g
  set Φ' : K →ₐ[k] series n E'.Q := (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.seriesMap i').comp Y.Φ
  have hVC' : IsValuationCompatible p η' Φ' := Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InvariantSubfields.hasZeroConstantCoeff_map Y.vc i' E'.iso
  have hD := ((hD0 K v hfr.vff hfr.thick n t hfr.sep E'.Q E'.big η' hη').2 Φ' hVC').1
  set Zb : Set (Fin j → E'.Q) := {b | IsInDomain b ∧ ∀ l, evalAt b (map (i' : E.Q →+* E'.Q) (beta Y.S hj l)) =
    i' (L.η (t (Fin.castLE hj l)))}
  have hZb : Zb.Countable := by
    obtain ⟨-, y, hy, -⟩ := hSep K n j Y.S.a t Y.S.M Y.S.base_mem hfr.sep hfr.vff.1 Y.S.pow_mem
    have hJ := Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse.norm_constantCoeff_jacobian_inverse hVC hFH Y.S hj E.big y hy
    have hJ' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun l => map (i' : E.Q →+* E'.Q) (beta Y.S hj l)) := by
      rw [Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse.jacobian_map]; exact const_norm_map _ E'.iso hJ
    exact countable_zeros E'.big hFZ _ (fun l => ⟨‖L.η (translationBound Y l)‖, fun J => by
      rw [coeff_map]; show ‖E'.i _‖ ≤ _; rw [E'.iso]; exact Y.S.vc.contr (translationBound Y l) _⟩) hJ' _
  let Good : (Fin j → E'.Q) → Prop := fun b => ∃ Q : K →ₐ[k] E'.Q, (IsNear (η' : K → E'.Q) Q ∧
    ∀ h ∈ chartBasis k t j, Q h = η' h) ∧ ∃ a : Fin n → E'.Q, IsInDomain a ∧ (∀ h, Q h = evalAt a (Φ' h)) ∧
      ∀ l : Fin j, evalAt a (map (i' : E.Q →+* E'.Q) (centerCoeff Y (Fin.castLE hj l))) = b l
  let Rep : (Fin j → E'.Q) → (K →ₐ[k] E'.Q) := fun b => if hb : Good b then hb.choose else η'
  refine ⟨Rep '' Zb, hZb.image Rep, fun Q hnear hBj => ?_⟩
  obtain ⟨a, ⟨ha, hQa⟩, -⟩ := hD Q hnear
  have hQa' : ∀ h, Q h = evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) := hQa
  obtain ⟨hxI, hQx⟩ := coords_eq hroot Y E' Q a ha hQa'
  set x : Fin n → E'.Q := fun m => evalAt a (map (E'.i : E.Q →+* E'.Q) (centerCoeff Y m))
  set b : Fin j → E'.Q := fun l => x (Fin.castLE hj l)
  have hbZ : b ∈ Zb := by
    refine ⟨fun l => hxI _, fun l => ?_⟩
    have e := hQx (translationBound Y l)
    rw [substitution_eq, map_up, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.evalAt_lift] at e
    rw [← hBj (t (Fin.castLE hj l)) (IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj l, l.2, rfl⟩)]
    exact e.symm
  have hgood : Good b := ⟨Q, ⟨hnear, hBj⟩, a, ha, hQa, fun l => rfl⟩
  have hRep : Rep b = hgood.choose := dif_pos hgood
  obtain ⟨⟨hnear', -⟩, a', ha', hQa'', hb'⟩ := hgood.choose_spec
  set Q' := hgood.choose
  obtain ⟨hx'I, hQx'⟩ := coords_eq hroot Y E' Q' a' ha' hQa''
  have hxx : ∀ m : Fin n, (m : ℕ) < j → x m = evalAt a' (map (E'.i : E.Q →+* E'.Q) (centerCoeff Y m)) := by
    intro m hm
    have e := hb' ⟨m, hm⟩
    have : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
    rw [this] at e
    rw [e]
    show x m = x (Fin.castLE hj ⟨m, hm⟩)
    rw [this]
  obtain ⟨g, hgG, hgn, hgQ⟩ := exists_function hDenseOrbitProperty E' η' Q' hnear'
  obtain ⟨z, hz, hQz⟩ := comp_eq Y H Ψ hOv hPo E' Q Q' x _ hxI hx'I hQx hQx' hxx g hgn hgQ
  exact ⟨Q', ⟨b, hbZ, hRep⟩, g, hgG, hgQ, z, hz, hQz⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
