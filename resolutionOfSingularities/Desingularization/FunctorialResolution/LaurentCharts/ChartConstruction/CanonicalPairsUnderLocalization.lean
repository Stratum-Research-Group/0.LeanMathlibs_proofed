import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsUnderLocalization
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.CanonicalBodiesAndHomogeneousIdeals
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsUnderLocalization
universe u

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
  (φ : K →+* K') (B : Set K')

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.baseChangeChart_piInverted (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (h : K) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S h 0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B S) (φ h) 0 := by
  have hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B S =
      Algebra.adjoin k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
        (fun b => AddMonoidAlgebra.single 0 b) '' B) := by
    have hb := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin φ B hkφ (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    rwa [Algebra.adjoin_eq] at hb
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin φ B hkφ]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (⟨x, hx | hx, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ B S hx))
    · rw [Set.mem_singleton_iff.mp hx, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse]
      exact Algebra.subset_adjoin (Or.inr rfl)
    · apply Algebra.subset_adjoin
      left
      rw [hS]
      exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  · apply Algebra.adjoin_le
    rintro _ (hx | hx)
    · have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B S ≤
          Algebra.adjoin k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0}) ∪
            (fun b => AddMonoidAlgebra.single 0 b) '' B) := by
        rw [hS]
        exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono Set.subset_union_left))
      exact hle hx
    · rw [Set.mem_singleton_iff.mp hx, ← _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse]
      exact Algebra.subset_adjoin (Or.inl ⟨_, Or.inr rfl, rfl⟩)

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.canonical_chartPair_localization : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsLocalize.{u} := by
  intro k _ s W Y _ _ _ _ b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ a ha r R R' C C' sz zG zG' cπ cπ' nπ nπ' O O' l l' Gn Gn' cn cn' nn nn'
    GJ GJ' cJ cJ' nJ nJ' h h' hR hR' hh0 hh0' hhm hhm' hO hO' hl hl' hcn hcn' hgn hgn' hcJ hcJ' hgJ hgJ' hgr hgr' hC hC'
    hcπ hcπ' hπ hπ' hzG hzG' B O₁ O₂ l₁ l₂ Gn₁ Gn₂ GJ₁ GJ₂ c₀ ci₀ c₀' ci₀' hc₀ hci₀ hc₀' hci₀' hOO hOO' hll hspn hspJ
    hunit hH hH'
  have hkφ₁ : ∀ c : k, φ₁ (algebraMap k _ c) ∈ B := fun c => Or.inl ⟨_, (hφ₁ _).symm⟩
  have hkφ₂ : ∀ c : k, φ₂ (algebraMap k _ c) ∈ B := fun c => Or.inl ⟨_, (hφ₂ _).symm⟩
  have hbw₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) = _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O₁ l₁ Gn₁ (φ₁ cn) nn GJ₁ (φ₁ cJ) nJ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_iteratedNormalizedBlowupChart k s W Y b₁ φ₁ hφ₁ a ha r O hO l Gn cn nn GJ cJ nJ
  have hbw₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O' l' Gn' cn' nn' GJ' cJ' nJ') = _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O₂ l₂ Gn₂ (φ₂ cn') nn' GJ₂ (φ₂ cJ') nJ' :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_iteratedNormalizedBlowupChart k s W Y b₂ φ₂ hφ₂ a ha r O' hO' l' Gn' cn' nn' GJ' cJ' nJ'
  have hbc₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O₁ l₁ Gn₁ (φ₁ cn) nn GJ₁ (φ₁ cJ) nJ) (φ₁ h) 0 := by
    rw [hR, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.baseChangeChart_piInverted φ₁ B hkφ₁, hbw₁]
  have hbc₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O₂ l₂ Gn₂ (φ₂ cn') nn' GJ₂ (φ₂ cJ') nJ') (φ₂ h') 0 := by
    rw [hR', _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.baseChangeChart_piInverted φ₂ B hkφ₂, hbw₂]
  have hm₁ : AddMonoidAlgebra.single 0 (φ₁ h) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O₁ l₁ Gn₁ (φ₁ cn) nn GJ₁ (φ₁ cJ) nJ := by
    have hx := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₁ B _ hhm
    rwa [AddMonoidAlgebra.mapRingHom_single, hbw₁] at hx
  have hm₂ : AddMonoidAlgebra.single 0 (φ₂ h') ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O₂ l₂ Gn₂ (φ₂ cn') nn' GJ₂ (φ₂ cJ') nJ' := by
    have hx := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₂ B _ hhm'
    rwa [AddMonoidAlgebra.mapRingHom_single, hbw₂] at hx
  have hsg : ∀ (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r)) (n : Fin r → ℤ) (c : _),
      AddMonoidAlgebra.single n c ∈ G →
        AddMonoidAlgebra.single n (φ c) ∈ AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' G :=
    fun φ G n c hx => ⟨_, hx, AddMonoidAlgebra.mapRingHom_single _ _ _⟩
  have hov0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.iteratedNormalizedBlowupChart_overlap k (FractionRing Γ(Y.variety.X, ⊤)) r O₁ O₂ l₁ l₂ (fun D => (map_ne_zero φ₁).mpr (hl D))
    (fun D => (map_ne_zero φ₂).mpr (hl' D)) c₀ ci₀ c₀' ci₀' hc₀ hci₀ hc₀' hci₀' hOO hOO' hll Gn₁ Gn₂ (φ₁ cn) (φ₂ cn')
    nn nn' ((map_ne_zero φ₁).mpr hcn) ((map_ne_zero φ₂).mpr hcn') (hsg φ₁ Gn nn cn hgn) (hsg φ₂ Gn' nn' cn' hgn')
    hspn GJ₁ GJ₂ (φ₁ cJ) (φ₂ cJ') nJ nJ' ((map_ne_zero φ₁).mpr hcJ) ((map_ne_zero φ₂).mpr hcJ')
    (hsg φ₁ GJ nJ cJ hgJ) (hsg φ₂ GJ' nJ' cJ' hgJ') hspJ
  have hov := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.localized_overlaps_and_even_units k (FractionRing Γ(Y.variety.X, ⊤)) r _ _ (φ₁ h) (φ₂ h') ((map_ne_zero φ₁).mpr hh0)
    ((map_ne_zero φ₂).mpr hh0') hm₁ hm₂ hov0.1 hov0.2.1 hov0.2.2.1 hov0.2.2.2
  rw [← hbc₁, ← hbc₂] at hov
  have hz₁ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.degreeZeroPart_baseChangeChart φ₁ B R hgr (C : Set _) hC
  have hz₂ := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.degreeZeroPart_baseChangeChart φ₂ B R' hgr' (C' : Set _) hC'
  have hπ₁ : AddMonoidAlgebra.single nπ (φ₁ cπ) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R := by
    have hx := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₁ B R hπ
    rwa [AddMonoidAlgebra.mapRingHom_single] at hx
  have hπ₂ : AddMonoidAlgebra.single nπ' (φ₂ cπ') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' := by
    have hx := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₂ B R' hπ'
    rwa [AddMonoidAlgebra.mapRingHom_single] at hx
  obtain ⟨v, hv, v', hv', hvv, hvv'⟩ := hunit
  have hkY : ∀ c : k, ∃ y : Γ(Y.variety.X, ⊤), algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) y =
      algebraMap k (FractionRing Γ(Y.variety.X, ⊤)) c := fun c => ⟨_, rfl⟩
  have hBS : ∀ (S : Set (FractionRing Γ(Y.variety.X, ⊤))) (y : Γ(Y.variety.X, ⊤)),
      algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) y ∈ S ∪ B := fun S y => Or.inr (Or.inl ⟨y, rfl⟩)
  let C₁ : Subalgebra Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) := Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C : Set _)) ∪ B)
  let C₂ : Subalgebra Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) := Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₂ '' (C' : Set _)) ∪ B)
  have hz₁' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (C₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) := by
    rw [hz₁, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.adjoin_carrier_eq_of_scalars hkY _ (hBS _)]
  have hz₂' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (C₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) := by
    rw [hz₂, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.adjoin_carrier_eq_of_scalars hkY _ (hBS _)]
  have ovc := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.compatibleOverlap_of_degreeZeroOverlap k (FractionRing Γ(Y.variety.X, ⊤)) Γ(Y.variety.X, ⊤) r (fun x => ⟨_, rfl⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') hov.1 hov.2.1 C₁ C₂ hz₁' hz₂'
    (φ₁ cπ) (φ₂ cπ') nπ nπ' ((map_ne_zero φ₁).mpr hcπ) ((map_ne_zero φ₂).mpr hcπ') hπ₁ hπ₂ v v' hv hv' hvv hvv'
  have hU : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' := Set.union_comm _ _
  have hv₂ : v ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) := by
    rw [hU]; exact hv
  have hv₂' : v' ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) := by
    rw [hU]; exact hv'
  have ovc' := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.compatibleOverlap_of_degreeZeroOverlap k (FractionRing Γ(Y.variety.X, ⊤)) Γ(Y.variety.X, ⊤) r (fun x => ⟨_, rfl⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R')
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) hov.2.1 hov.1 C₂ C₁ hz₂' hz₁'
    (φ₂ cπ') (φ₁ cπ) nπ' nπ ((map_ne_zero φ₂).mpr hcπ') ((map_ne_zero φ₁).mpr hcπ) hπ₂ hπ₁ v' v hv₂' hv₂ hvv' hvv
  obtain ⟨⟨c, m, hc, hcm, hadj⟩, hzero, hzg, hhI⟩ := ovc
  obtain ⟨⟨c', m', hc', hcm', hadj'⟩, -, -, -⟩ := ovc'
  have hRA : ∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R := by
    intro x
    have hx : AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) := by
      rw [hC]; exact ⟨_, C.algebraMap_mem x, rfl⟩
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hx).1
  have hRA' : ∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R' := by
    intro x
    have hx : AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) := by
      rw [hC']; exact ⟨_, C'.algebraMap_mem x, rfl⟩
    exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 hx).1
  set Ov := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') with hOv
  have h1O : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R ≤ Ov := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h2O : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' ≤ Ov := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have himg : ∀ (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)) (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)),
      (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' S =
        AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' S :=
    fun φ S => Set.image_congr fun f _ => _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ f
  have hspanMono : ∀ {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)}, G ⊆ G' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Ov G ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Ov G' :=
    fun hG => Ideal.span_mono fun x hx => hG hx
  have hHle₁ : ∀ D, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ ''
      ((fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ : Set R)) ⊆
      (fun x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ''
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R) (φ₁ cπ) nπ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R)) := by
    rintro D _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeHom_mem_divisorIdeal φ₁ B hkφ₁ R D cπ nπ hf, rfl⟩
  have hHle₂ : ∀ D, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ ''
      ((fun x : R' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R' cπ' nπ' : Set R')) ⊆
      (fun x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R' => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) ''
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') (φ₂ cπ') nπ' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R')) := by
    rintro D _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeHom_mem_divisorIdeal φ₂ B hkφ₂ R' D cπ' nπ' hf, rfl⟩
  refine ⟨c, m, hc, hcm, hadj, ⟨c', m', hc', hcm', ?_⟩, ?_, ?_, ?_, _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_laurentChart_flat k s W Y b₁ φ₁ hφ₁ a ha r R hRA,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_laurentChart_flat k s W Y b₂ φ₂ hφ₂ a ha r R' hRA'⟩
  · rw [← hU]; exact hadj'
  · rw [hzero]
    congr 1
    have hU3 : (φ₁ '' (C : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ B) ∪ (φ₂ '' (C' : Set _) ∪ B) =
        φ₁ '' (C : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ φ₂ '' (C' : Set _) ∪ B := by
      ext z; simp only [Set.mem_union]; tauto
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.adjoin_union_adjoin_adjoin, hU3, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.adjoin_carrier_eq_of_scalars hkY _ (hBS _)]
  · intro l₀
    rw [hzG, hzG', Set.image_singleton, Set.image_singleton, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom,
      _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single]
    exact hzg
  · intro D
    rw [himg, himg]
    apply le_antisymm
    · exact (hspanMono (hHle₁ D)).trans ((hhI D).le.trans (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.idealOfSet_image_le_of_le h2O (hH' D)))
    · exact (hspanMono (hHle₂ D)).trans ((hhI D).ge.trans (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.idealOfSet_image_le_of_le h1O (hH D)))

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsUnderLocalization
