import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.CanonicalBlowupTower.NormalizedBlowupsIso
import Desingularization.FunctorialResolution.CanonicalBlowupTower.PushforwardIdeal
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.BaseChangeOfStages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {N N' : Scheme.{u}} (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N) (fN : N' ⟶ N)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageWithMap : ∀ t, Σ Z : Scheme.{u}, Z ⟶ X (t + 1)
  | 0 => ⟨pullback ρ1 fN, pullback.fst _ _⟩
  | t + 1 => ⟨pullback (πs (t + 1)) (baseChangeStageWithMap t).2, pullback.fst _ _⟩

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage : ℕ → Scheme.{u}
  | 0 => N'
  | t + 1 => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageWithMap X πs ρ1 fN t).1

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj : ∀ t, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN (t + 1) ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN t
  | 0 => (pullback.snd ρ1 fN : pullback ρ1 fN ⟶ N')
  | t + 1 => (pullback.snd (πs (t + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageWithMap X πs ρ1 fN t).2 : pullback (πs (t + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageWithMap X πs ρ1 fN t).2 ⟶ _)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN 1 ⟶ N' := (pullback.snd ρ1 fN : pullback ρ1 fN ⟶ N')

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageMap (t : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN (t + 1) ⟶ X (t + 1) := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageWithMap X πs ρ1 fN t).2

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeCenters (nn : ∀ t, (X t).IdealSheafData) : ∀ t, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN t).IdealSheafData
  | 0 => ⊤
  | t + 1 => (nn (t + 1)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageMap X πs ρ1 fN t)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChange_isPullback : ∀ t, IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageMap X πs ρ1 fN t)
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 fN) t) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) fN
  | 0 => IsPullback.of_hasPullback ρ1 fN
  | t + 1 => (IsPullback.of_hasPullback (πs (t + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageWithMap X πs ρ1 fN t).2).paste_vert (baseChange_isPullback t)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.towerPushforwardIdeal_comap_flat [Flat fN] (B : N.IdealSheafData) (nn : ∀ t, (X t).IdealSheafData) (d : ℕ → ℕ) :
    ∀ m, (∀ t < m, QuasiCompact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) ∧ QuasiSeparated (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t)) →
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m).comap fN = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 fN) (B.comap fN)
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeCenters X πs ρ1 fN nn) d m
  | 0, _ => rfl
  | m + 1, h => by
    have := (h m (Nat.lt_succ_self m)).1
    have := (h m (Nat.lt_succ_self m)).2
    change (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 m) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d m) (nn (m + 1)) (d m)).comap fN =
      _root_.Desingularization.FunctorialResolution.Composition.composedIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 fN) m) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 fN)
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 fN) (B.comap fN) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeCenters X πs ρ1 fN nn) d m) ((nn (m + 1)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageMap X πs ρ1 fN m)) (d m)
    rw [_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.pushforwardIdeal_comap_flat (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChange_isPullback X πs ρ1 fN m),
      towerPushforwardIdeal_comap_flat B nn d m (fun t ht => h t (Nat.lt_succ_of_lt ht))]

end

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.step_iso {Na Nb Xa Xb Xa' Xb' : Scheme.{u}} [IsLocallyNoetherian Xa] [IsReduced Xa] (eN : Na ≅ Nb)
    (e : Xa ≅ Xb) {ρa : Xa ⟶ Na} {ρb : Xb ⟶ Nb} (hρ : e.hom ≫ ρb = ρa ≫ eN.hom) {Ka : Na.IdealSheafData}
    {Kb : Nb.IdealSheafData} (hK : Ka = Kb.comap eN.hom) {nna : Xa.IdealSheafData} {nnb : Xb.IdealSheafData}
    (hn : nna = nnb.comap e.hom) {πa : Xa' ⟶ Xa} {πb : Xb' ⟶ Xb} (ha : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup πa nna) (hb : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup πb nnb) :
    (∀ d, _root_.Desingularization.FunctorialResolution.Composition.composedIdeal ρa Ka nna d = (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal ρb Kb nnb d).comap eN.hom) ∧
      ∃ e' : Xa' ≅ Xb', e'.hom ≫ πb = πa ≫ e.hom ∧ e'.hom ≫ πb ≫ ρb = (πa ≫ ρa) ≫ eN.hom := by
  refine ⟨fun d => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.pushforwardIdeal_congr_iso eN e hρ hK hn d, ?_⟩
  have hb' := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isNormalizedBlowup_comp_iso hb e.symm
  rw [Iso.symm_hom, Iso.symm_inv, ← hn] at hb'
  obtain ⟨e', he'⟩ := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.normalizedBlowup_unique ha hb'
  have h1 : e'.hom ≫ πb = πa ≫ e.hom := by rw [← he']; simp
  refine ⟨e', h1, ?_⟩
  rw [reassoc_of% h1, hρ, Category.assoc]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.towerPushforwardIdeal_congr_iso {S Na Nb : Scheme.{u}} (Xa Xb : ℕ → Scheme.{u}) (πa : ∀ t, Xa (t + 1) ⟶ Xa t)
    (πb : ∀ t, Xb (t + 1) ⟶ Xb t) (ρa : Xa 1 ⟶ Na) (ρb : Xb 1 ⟶ Nb) (ua : Na ⟶ S) (ub : Nb ⟶ S)
    (Ba : Na.IdealSheafData) (Bb : Nb.IdealSheafData) (nna : ∀ t, (Xa t).IdealSheafData)
    (nnb : ∀ t, (Xb t).IdealSheafData) (n : ℕ) (eN : Na ≅ Nb) (hN : eN.hom ≫ ub = ua) (hB : Ba = Bb.comap eN.hom)
    (e1 : Xa 1 ≅ Xb 1) (h1 : e1.hom ≫ ρb = ρa ≫ eN.hom)
    (hla : ∀ t, 0 < t → t < n → IsLocallyNoetherian (Xa t) ∧ IsReduced (Xa t))
    (hπa : ∀ t, 0 < t → t < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πa t) (nna t)) (hπb : ∀ t, 0 < t → t < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πb t) (nnb t))
    (hch : ∀ t, t + 1 < n → ∀ e : Xa (t + 1) ≅ Xb (t + 1),
      e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite Xb πb ρb t ≫ ub = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite Xa πa ρa t ≫ ua → nna (t + 1) = (nnb (t + 1)).comap e.hom) :
    ∀ t, t < n → ∃ e : Xa (t + 1) ≅ Xb (t + 1), e.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite Xb πb ρb t = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite Xa πa ρa t ≫ eN.hom ∧
      ∀ d, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal Xa πa ρa Ba nna d t = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal Xb πb ρb Bb nnb d t).comap eN.hom
  | 0, _ => ⟨e1, h1, fun _ => hB⟩
  | t + 1, ht => by
    obtain ⟨e, he, hK⟩ := towerPushforwardIdeal_congr_iso Xa Xb πa πb ρa ρb ua ub Ba Bb nna nnb n eN hN hB e1 h1 hla hπa hπb hch t
      (by omega)
    have hn := hch t ht e (by rw [reassoc_of% he, hN])
    have := (hla (t + 1) (by omega) ht).1
    have := (hla (t + 1) (by omega) ht).2
    obtain ⟨e', -, he'⟩ := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.step_iso eN e he (hK fun _ => 0) hn (hπa (t + 1) (by omega) ht)
      (hπb (t + 1) (by omega) ht)).2
    exact ⟨e', he', fun d => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.step_iso eN e he (hK d) hn (hπa (t + 1) (by omega) ht)
      (hπb (t + 1) (by omega) ht)).1 (d t)⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isMaximalPoint_image_of_normalized_chain {S N : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (X : ℕ → Scheme.{u})
    (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N) (uN : N ⟶ S) (n : ℕ) {J : S.IdealSheafData}
    (h1 : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ρ1 ≫ uN) J) (nn : ∀ t, (X t).IdealSheafData) (hπ : ∀ t, 0 < t → t < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πs t) (nn t)) :
    ∀ t, t < n → IsLocallyNoetherian (X (t + 1)) ∧ _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme (X (t + 1)) ∧
      ∀ x, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint x → _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t ≫ uN) x)
  | 0, _ => ⟨_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isLocallyNoetherian_of_isNormalizedBlowup h1, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isNormal_of_isNormalizedBlowup h1, fun _ hx => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isNormalizedBlowup h1 hx⟩
  | t + 1, ht => by
    obtain ⟨hl, hnm, hm⟩ := isMaximalPoint_image_of_normalized_chain X πs ρ1 uN n h1 nn hπ t (by omega)
    have : IsLocallyNoetherian (X (t + 1)) := hl
    have : IsReduced (X (t + 1)) := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isReduced_of_isNormal hnm
    have h := hπ (t + 1) (by omega) ht
    refine ⟨_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isLocallyNoetherian_of_isNormalizedBlowup h, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isNormal_of_isNormalizedBlowup h, fun x hx => ?_⟩
    rw [show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 (t + 1) ≫ uN = πs (t + 1) ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t ≫ uN) from Category.assoc _ _ _,
      Scheme.Hom.comp_apply]
    exact hm _ (_root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isNormalizedBlowup h hx)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isProper_towerComposite {N : Scheme.{u}} (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (ρ1 : X 1 ⟶ N) (n : ℕ)
    (h1 : IsProper ρ1) (hπ : ∀ t, 0 < t → t < n → IsProper (πs t)) : ∀ t, t < n → IsProper (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t)
  | 0, _ => h1
  | t + 1, ht => by
    have := isProper_towerComposite X πs ρ1 n h1 hπ t (by omega)
    have := hπ (t + 1) (by omega) ht
    exact (inferInstance : IsProper (πs (t + 1) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t))

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.BaseChangeOfStages
