import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
open scoped NNReal
universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsPolynomialPBasisAction : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (G : GroundField p K v),
    (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) → (∃ x : K, v x ≠ 0 ∧ v x ≠ 1) →
    Desingularization.LogResolution.ThickLocalUniformization.IsThick p v → IsNormalizedGroundField p G →
    ((Desingularization.rationalRank v + Desingularization.residueTrdeg G.kap v : ℕ) : Cardinal.{u}) < Algebra.trdeg G.kap K → Desingularization.LogResolution.FFiniteRings.GroundFieldChange.HasPolynomialFamily p v

variable {k p}

theorem existsPolynomialPBasisAction_of_normalForm_descent (h0 : ExistsInitialState k p) (hT : HasNormalFormEverywhere k p) (hS : NormalFormExists k p) (hA : OrthonormalFrameExtension k p)
    (hD : ∀ κ, FrameEnlargesToDatum k p κ) (hF : FinitePairsOfWound k p) (hI : ExistsInvariantDescentLevel k p) (hFl : ExistsFlatDescentLevel k p)
    (hG : PolyActOfCountable k p) (hDk : DeckTransformPropertiesAtAllLevels k p) (hAl : PolynomialFamilyOfDeckTransformationProperties k p) (hAx : PolyActOrNextState k p) (hE : NotWoundAtEnd k p) :
    ExistsPolynomialPBasisAction k p := by
  intro K _ _ v G hk hv hth hN hc
  obtain ⟨G, -, n, t, s, e', fr, st⟩ := h0 K v G hk hv hth hN hc
  have hsn : s < n := by
    obtain ⟨e0, d0, r, -, -, h, -⟩ := fr.lay
    omega
  by_contra hb
  have dat : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (η : K →ₐ[k] Q) (j : ℕ)
      (hj : j ≤ n) (κ : QuotientKind) (Y : DescentLevel p η t j hj κ), Y.sF = s → Y.eF = e' → Y.T.an.kap = G.kap → s ≤ j →
      (∀ g, ‖η g‖ = v g) → CardLtResidueField (Set.range η) →
      Y.T.toUltrametricSetting.OrthonormalOverUnitBall ∧ ∃ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F), Δ.IsWound := by
    intro Q _ _ _ η j hj κ Y ys ye yk hsj hη hsm
    obtain ⟨o, f⟩ := hA K Q v G η hv hth hη hsm _ _ _ _ Y.T
    obtain ⟨F, -⟩ := f 0 (fun _ => 1) rfl (by
      haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      rw [linearIndependent_unique_iff]; simp)
    obtain ⟨F', -, ⟨Δ⟩⟩ := hD κ K Q v G η n t s e' j hj hη fr hsj Y ys ye yk F
    refine ⟨o, F', Δ, ?_⟩
    by_contra h; exact hb (hG K Q v G η hv hth hη hsm _ _ _ _ Y.T F' Δ o Y.cnt h)
  have two : ∀ j (hj : j ≤ n), s ≤ j → ExistsTangentModelState k p v t j s e' →
      ∃ (Q : Type u) (_ : NormedField Q) (_ : IsUltrametricDist Q) (_ : Algebra k Q) (η : K →ₐ[k] Q)
        (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q ∧ (∀ g, ‖η g‖ = v g) ∧ CardLtResidueField (Set.range η) ∧ S.HasNormDetectingFibers ∧ HasFiberCloseToConstant k p S s e' ∧
          DeckTransformProperties S hj := by
    rintro j hj hsj ⟨P, _, _, _, ι, big, hι, hsm, S, J, h3⟩
    obtain ⟨Q, _, _, _, η, Y, hη, hsmQ, ys, ye, yk, -⟩ := hS K P v G ι hv hth hι hsm n t s e' j hj S .top fr hsj big
      J h3 (hT K P v G ι hv hth hι hsm n t j hj S big) (by simp)
    have h3S : HasFiberCloseToConstant k p Y.S s e' := ys ▸ ye ▸ Y.fiberCloseToConstant
    exact ⟨Q, inferInstance, inferInstance, inferInstance, η, Y.S, Y.T.big, hη, hsmQ, Y.J, h3S,
      hDk K Q v G η n t s e' j hj hη fr hsj Y ys ye yk⟩
  have step : ∀ j, s ≤ j → j < n → ExistsTangentModelState k p v t (j + 1) s e' → ExistsTangentModelState k p v t j s e' := by
    intro j hsj hjn st
    have hj : j + 1 ≤ n := hjn
    have a : s ≤ j + 1 := by omega
    obtain ⟨P, _, _, _, ι, S, big, hι, hsm, J, h3, df⟩ := two _ hj a st
    obtain ⟨Q, _, _, _, η, Y, hη, hsmQ, ys, ye, yk, d1, d2⟩ := hS K P v G ι hv hth hι hsm n t s e' _ hj S .top fr a
      big J h3 (hT K P v G ι hv hth hι hsm n t _ hj S big) (by simp)
    obtain ⟨o, F, -⟩ := dat Q η _ hj _ Y ys ye yk a hη hsmQ
    have fin : DeckTransformationsFinite S hj := by
      refine d2 ?_ df
      by_contra h
      exact hb (hAl K Q v G η n t s e' _ hj hη fr a Y ys ye yk (d1 df)
        (hDk K Q v G η n t s e' _ hj hη fr a Y ys ye yk) h o ⟨F⟩)
    obtain ⟨Q₂, _, _, _, η₂, Y₂, hη₂, hsm₂, ys₂, ye₂, yk₂, e1, -⟩ := hS K P v G ι hv hth hι hsm n t s e' _ hj S .inv
      fr a big J h3 (hI K P v G ι hv hth hι hsm n t _ hj S big fr.sep df fin) (fun _ => df)
    obtain ⟨-, F₂, Δ₂, w₂⟩ := dat Q₂ η₂ _ hj _ Y₂ ys₂ ye₂ yk₂ a hη₂ hsm₂
    have f₂ := hF K Q₂ v G η₂ n t s e' _ hj hη₂ fr a Y₂ ys₂ ye₂ yk₂ (e1 df) F₂ Δ₂ w₂
    have h3₂ : HasFiberCloseToConstant k p Y₂.S s e' := ys₂ ▸ ye₂ ▸ Y₂.fiberCloseToConstant
    obtain ⟨Q₃, _, _, _, η₃, Y₃, hη₃, hsm₃, ys₃, ye₃, yk₃, -⟩ := hS K Q₂ v G η₂ hv hth hη₂ hsm₂ n t s e' _ hj Y₂.S
      .flat fr a Y₂.T.big Y₂.J h3₂ (hFl K Q₂ v G η₂ hv hth hη₂ hsm₂ n t _ hj Y₂.S Y₂.T.big fr.sep f₂) (by simp)
    obtain ⟨o₃, F₃, Δ₃, w₃⟩ := dat Q₃ η₃ _ hj _ Y₃ ys₃ ye₃ yk₃ a hη₃ hsm₃
    exact (hAx K Q₃ v G η₃ hv hth hη₃ hsm₃ n t s e' j hj fr hsj Y₃ F₃ Δ₃ ys₃ ye₃ yk₃ o₃ w₃).resolve_left hb
  have key : ∀ d, d ≤ n - s → ExistsTangentModelState k p v t (n - d) s e' := by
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
  obtain ⟨P, _, _, _, ι, S, big, hι, hsm, J, h3, df⟩ := two s hsn.le le_rfl h2
  obtain ⟨Q, _, _, _, η, Y, hη, hsmQ, ys, ye, yk, d1, -⟩ := hS K P v G ι hv hth hι hsm n t s e' _ hsn.le S .top fr
    le_rfl big J h3 (hT K P v G ι hv hth hι hsm n t _ hsn.le S big) (by simp)
  obtain ⟨o, F, Δ, w⟩ := dat Q η _ hsn.le _ Y ys ye yk le_rfl hη hsmQ
  exact hE K Q v G η n t s e' s hsn.le hη fr le_rfl Y ys ye yk rfl hsn (d1 df) F Δ o w

end Desingularization.LogResolution.DeckTransformations
