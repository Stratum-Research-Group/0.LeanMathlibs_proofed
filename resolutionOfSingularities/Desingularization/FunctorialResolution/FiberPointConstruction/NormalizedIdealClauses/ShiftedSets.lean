import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.SmoothPairIndependence.ChartTransitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
namespace Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ShiftedSets
universe u

section

noncomputable section

section

variable (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (l : ℕ) (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) : Set K :=
  {z | ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)), z = x * Ring.inverse (c * c') ^ j ∧
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∈
      _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.blowupCenterIdealShift k Q l hc hc'}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift_zero (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q 0 c c' hc hc' = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc' := rfl

omit [Algebra k A] in
lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mul_mem_reesDegree_one_one (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) :
    c * c' ∈ Q.piece (1, 1) :=
  Q.mul_mem_piece (0 + 1, 0) (0, 0 + 1) _ _ hc hc'

variable [Algebra.FiniteType k A]

set_option maxHeartbeats 800000 in
private theorem normalizedSetShift_subset_span (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG) (l : ℕ) {c₁ c₁' c₂ c₂' : K}
    (hc₁ : c₁ ∈ Q.piece (0 + 1, 0)) (hc₁' : c₁' ∈ Q.piece (0, 0 + 1))
    (hc₂ : c₂ ∈ Q.piece (0 + 1, 0)) (hc₂' : c₂' ∈ Q.piece (0, 0 + 1))
    (hn₁ : IsUnit (c₁ * c₁')) (hn₂ : IsUnit (c₂ * c₂')) (S : Subalgebra A K)
    (hS : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c₁ c₁' ⊆ S) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q l c₁ c₁' hc₁ hc₁' ⊆ Submodule.span S (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q l c₂ c₂' hc₂ hc₂') := by
  rintro _ ⟨j, x, hx, rfl, hw⟩
  have hmem : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition Q hc₁ hc₁' hc₂ hc₂' (algebraMap Q.bigradedAlgebra (Q.Chart hc₁ hc₁') (Q.generator hx) *
      IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁') ^ j) ∈
      Ideal.map (algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')) (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.blowupCenterIdealShift k Q l hc₂ hc₂') := by
    rw [← _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_blowupCenterIdealShift_overlap Q hc₁ hc₁' hc₂ hc₂' k hFG l]
    exact Ideal.mem_map_of_mem _ hw
  have hkey : ∀ (X Λ G I : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂'), Λ * G = 1 → X * I ^ j = X * Λ ^ j * (G * I) ^ j := by
    intro X Λ G I h
    rw [show X * Λ ^ j * (G * I) ^ j = X * (Λ * G) ^ j * I ^ j by ring, h, one_pow, mul_one]
  have heq : algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')
      (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂') ^ j) =
      _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition Q hc₁ hc₁' hc₂ hc₂' (algebraMap Q.bigradedAlgebra (Q.Chart hc₁ hc₁') (Q.generator hx) *
        IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁') ^ j) *
      algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')
        (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁') * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂')) ^ j := by
    have a1 : algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx)) =
        algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hx) :=
      (IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hx)).symm
    have a2 : algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')) =
        algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁') :=
      (IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁')).symm
    have a3 : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition Q hc₁ hc₁' hc₂ hc₂' (algebraMap Q.bigradedAlgebra (Q.Chart hc₁ hc₁') (Q.generator hx) *
        IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁') ^ j) = algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hx) *
        _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition Q hc₁ hc₁' hc₂ hc₂' (IsLocalization.Away.invSelf (Q.generator hc₁ * Q.generator hc₁')) ^ j := by
      rw [(_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition Q hc₁ hc₁' hc₂ hc₂').map_mul, (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition Q hc₁ hc₁' hc₂ hc₂').map_pow, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition_algebraMap]
    have a4 : algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')
        (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁') * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂')) =
        algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁') *
        algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂')) := by
      rw [(algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')).map_mul, a2]
    have a5 : algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')
        (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂') ^ j) =
        algebraMap Q.bigradedAlgebra (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (Q.generator hx) *
        algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') (IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂')) ^ j := by
      rw [(algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')).map_mul,
        (algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')).map_pow, a1]
    rw [a3, a4, a5]
    exact hkey _ _ _ _ (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.chartTransition_invSelf Q hc₁ hc₁' hc₂ hc₂')
  have hmem2 := Ideal.mul_mem_right (algebraMap (Q.Chart hc₂ hc₂') (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂')
      (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁') * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂')) ^ j)
    _ hmem
  rw [← heq] at hmem2
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁'))) (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapChart Q hc₁ hc₁' hc₂ hc₂') _ _).1 hmem2
  have hpow₁ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.pow_mem_reesDegree Q (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mul_mem_reesDegree_one_one Q hc₁ hc₁') n
  have hx' : x * (c₁ * c₁') ^ n ∈ Q.piece (j + n, j + n) := Q.mul_mem_piece (j, j) (n, n) _ _ hx hpow₁
  have hel : Q.generator hx' = Q.generator hx * (Q.generator hc₁ * Q.generator hc₁') ^ n := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coe_el_eq_single, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coe_el_eq_single, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coe_el_eq_single, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coe_el_eq_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext <;> simp
  have hz' : x * (c₁ * c₁') ^ n * Ring.inverse (c₂ * c₂') ^ (j + n) ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q l c₂ c₂' hc₂ hc₂' := by
    refine ⟨j + n, _, hx', rfl, ?_⟩
    have e : algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx') * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂') ^ (j + n) =
        algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hc₁ * Q.generator hc₁') ^ n *
          (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂') ^ j) *
          IsLocalization.Away.invSelf (Q.generator hc₂ * Q.generator hc₂') ^ n := by
      rw [hel, (algebraMap Q.bigradedAlgebra (Q.Chart hc₂ hc₂')).map_mul, map_pow]
      ring
    rw [e]
    exact Ideal.mul_mem_right _ _ hn
  have hr : (c₂ * c₂') ^ (j + n) * Ring.inverse (c₁ * c₁') ^ (j + n) ∈ S :=
    hS ⟨j + n, _, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.pow_mem_reesDegree Q (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mul_mem_reesDegree_one_one Q hc₂ hc₂') (j + n), rfl⟩
  have hsm := Submodule.smul_mem (Submodule.span S (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q l c₂ c₂' hc₂ hc₂')) (⟨_, hr⟩ : S)
    (Submodule.subset_span hz')
  have i₁ := Ring.mul_inverse_cancel _ hn₁
  have i₂ := Ring.mul_inverse_cancel _ hn₂
  have hid : x * Ring.inverse (c₁ * c₁') ^ j =
      (c₂ * c₂') ^ (j + n) * Ring.inverse (c₁ * c₁') ^ (j + n) *
      (x * (c₁ * c₁') ^ n * Ring.inverse (c₂ * c₂') ^ (j + n)) := by
    rw [show (c₂ * c₂') ^ (j + n) * Ring.inverse (c₁ * c₁') ^ (j + n) *
        (x * (c₁ * c₁') ^ n * Ring.inverse (c₂ * c₂') ^ (j + n)) =
        x * Ring.inverse (c₁ * c₁') ^ j *
          (((c₁ * c₁') * Ring.inverse (c₁ * c₁')) ^ n *
            ((c₂ * c₂') * Ring.inverse (c₂ * c₂')) ^ (j + n)) by ring,
      i₁, i₂, one_pow, one_pow, mul_one, mul_one]
  rw [hid]
  exact hsm

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.span_normalizedSetShift_eq_overlap (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (hFG : Q.bigradedAlgebra.FG) (l : ℕ) {c₁ c₁' c₂ c₂' : K}
    (hc₁ : c₁ ∈ Q.piece (0 + 1, 0)) (hc₁' : c₁' ∈ Q.piece (0, 0 + 1))
    (hc₂ : c₂ ∈ Q.piece (0 + 1, 0)) (hc₂' : c₂' ∈ Q.piece (0, 0 + 1))
    (hn₁ : IsUnit (c₁ * c₁')) (hn₂ : IsUnit (c₂ * c₂')) :
    Submodule.span (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c₁ c₁' ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c₂ c₂')) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q l c₁ c₁' hc₁ hc₁') =
      Submodule.span (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c₁ c₁' ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c₂ c₂')) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedSetShift k Q l c₂ c₂' hc₂ hc₂') :=
  le_antisymm
    (Submodule.span_le.2 (normalizedSetShift_subset_span k Q hFG l hc₁ hc₁' hc₂ hc₂' hn₁ hn₂ _
      (fun _ hz => Algebra.subset_adjoin (Or.inl hz))))
    (Submodule.span_le.2 (normalizedSetShift_subset_span k Q hFG l hc₂ hc₂' hc₁ hc₁' hn₂ hn₁ _
      (fun _ hz => Algebra.subset_adjoin (Or.inr hz))))

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ShiftedSets
