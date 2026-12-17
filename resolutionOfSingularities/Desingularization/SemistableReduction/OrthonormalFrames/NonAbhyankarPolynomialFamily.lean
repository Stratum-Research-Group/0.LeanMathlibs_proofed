import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable {k : Type u} [Field k] {p : ℕ}

theorem hasPolynomialFamilyOfNotAbhyankar_of_towerProperties (h0 : ExistsInitialFrame k p) (hT : HasTerminalTowerLevel k p) (hS : ExistsIsometricTowerLevel k p) (hA : ExistsOrthonormalFrameExtending k p)
    (hD : ∀ κ, DatumExists k p κ) (hF : FiniteZeroPairsOfWound k p) (hI : HasInvLevelOfDeckFinite k p) (hFl : HasFlatLevelOfFinitePairs k p)
    (hG : PolyActOfNotWound k p) (hDk : DeckTransformPropertiesAtAllLevels k p) (hAl : PolyActOfInfiniteDecks k p) (hAx : WoundDatumDichotomy k p) (hE : NotWoundAtEnd k p) :
    HasPolynomialFamilyOfNotAbhyankar k := by
  intro K _ _ v hv hth hc
  obtain ⟨n, t, s, fr, hn, hs, st⟩ := h0 K v hv hth
  have hsn : s < n := by
    rw [← hn] at hc
    have : Desingularization.rationalRank v + Desingularization.residueTrdeg k v < n := by exact_mod_cast hc
    omega
  by_contra hb
  have dat : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (η : K →ₐ[k] Q) (j : ℕ)
      (hj : j ≤ n) (κ : DiscQuotientKind) (Y : LevelData p η t j hj κ), s ≤ j → (∀ g, ‖η g‖ = v g) →
      Y.T.toTangentSetting.OrthonormalPreserved ∧ ∃ (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F), Δ.IsWound := by
    intro Q _ _ _ η j hj κ Y hsj hη
    obtain ⟨o, f⟩ := hA K Q v η hv hth hη _ _ _ _ Y.T
    obtain ⟨F, -⟩ := f 0 (fun _ => 1) rfl (by
      haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      rw [linearIndependent_unique_iff]; simp)
    obtain ⟨Δ⟩ := hD κ K Q v η n t s j hj hη fr hsj Y F
    refine ⟨o, F, Δ, ?_⟩
    by_contra h; exact hb (hG K Q v η hv hth hη _ _ _ _ Y.T F Δ o Y.cnt h)
  have two : ∀ j (hj : j ≤ n), s ≤ j → ExistsPowerSeriesModel k p v t j →
      ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (η : K →ₐ[k] Q)
        (S : PowerSeriesModel p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ (∀ g, ‖η g‖ = v g) ∧ S.HasFiberRestrictionCoordsBoundingCoeffs ∧ DeckProperties S hj := by
    rintro j hj hsj ⟨P, _, _, _, ι, big, hι, S, J⟩
    obtain ⟨Q, _, _, _, η, Y, hη, -⟩ := hS K P v ι hv hth hι n t s j hj S .top fr hsj big J
      (hT K P v ι hv hth hι n t j hj S big) (by simp)
    exact ⟨Q, inferInstance, inferInstance, inferInstance, η, Y.S, Y.T.big, hη, Y.J, hDk K Q v η n t s j hj hη fr hsj Y⟩
  have step : ∀ j, s ≤ j → j < n → ExistsPowerSeriesModel k p v t (j + 1) → ExistsPowerSeriesModel k p v t j := by
    intro j hsj hjn st
    have hj : j + 1 ≤ n := hjn
    have a : s ≤ j + 1 := by omega
    obtain ⟨P, _, _, _, ι, S, big, hι, J, df⟩ := two _ hj a st
    obtain ⟨Q, _, _, _, η, Y, hη, d1, d2⟩ := hS K P v ι hv hth hι n t s _ hj S .top fr a big J
      (hT K P v ι hv hth hι n t _ hj S big) (by simp)
    obtain ⟨o, F, -⟩ := dat Q η _ hj _ Y a hη
    have fin : DeckTransformationsFinite S hj := by
      refine d2 ?_ df
      by_contra h
      exact hb (hAl K Q v η n t s _ hj hη fr a Y (d1 df) (hDk K Q v η n t s _ hj hη fr a Y) h o ⟨F⟩)
    obtain ⟨Q₂, _, _, _, η₂, Y₂, hη₂, e1, -⟩ := hS K P v ι hv hth hι n t s _ hj S .inv fr a big J
      (hI K P v ι hv hth hι n t _ hj S big fr.sep df fin) (fun _ => df)
    obtain ⟨-, F₂, Δ₂, w₂⟩ := dat Q₂ η₂ _ hj _ Y₂ a hη₂
    have f₂ := hF K Q₂ v η₂ n t s _ hj hη₂ fr a Y₂ (e1 df) F₂ Δ₂ w₂
    obtain ⟨Q₃, _, _, _, η₃, Y₃, hη₃, -⟩ := hS K Q₂ v η₂ hv hth hη₂ n t s _ hj Y₂.S .flat fr a Y₂.T.big
      Y₂.J (hFl K Q₂ v η₂ hv hth hη₂ n t _ hj Y₂.S Y₂.T.big fr.sep f₂) (by simp)
    obtain ⟨o₃, F₃, Δ₃, w₃⟩ := dat Q₃ η₃ _ hj _ Y₃ a hη₃
    exact (hAx K Q₃ v η₃ hv hth hη₃ n t s j hj fr hsj Y₃ F₃ Δ₃ o₃ w₃).resolve_left hb
  have key : ∀ d, d ≤ n - s → ExistsPowerSeriesModel k p v t (n - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using st
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have e : n - d = n - (d + 1) + 1 := by omega
      rw [e] at h1
      exact step _ (by omega) (by omega) h1
  have h2 := key (n - s) le_rfl
  have e : n - (n - s) = s := by omega
  rw [e] at h2
  obtain ⟨P, _, _, _, ι, S, big, hι, J, df⟩ := two s hsn.le le_rfl h2
  obtain ⟨Q, _, _, _, η, Y, hη, d1, -⟩ := hS K P v ι hv hth hι n t s _ hsn.le S .top fr le_rfl big J
    (hT K P v ι hv hth hι n t _ hsn.le S big) (by simp)
  obtain ⟨o, F, Δ, w⟩ := dat Q η _ hsn.le _ Y le_rfl hη
  exact hE K Q v η n t s s hsn.le hη fr le_rfl Y rfl hsn (d1 df) F Δ o w

end Desingularization.SemistableReduction.AffinoidFrames
