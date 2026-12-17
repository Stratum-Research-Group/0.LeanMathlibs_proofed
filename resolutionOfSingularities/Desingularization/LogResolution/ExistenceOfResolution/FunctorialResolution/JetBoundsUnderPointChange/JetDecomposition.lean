import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.CoordinateMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.TaylorFirstOrder
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.JetDecomposition
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.eq_of_mem_span_pair_sq {R : Type*} [CommRing R] (c0 ξ x : R) (hx : x ∈ Ideal.span ({c0, ξ} : Set R) ^ 2) :
    ∃ q0 q1 q2 : R, x = c0 ^ 2 * q0 + c0 * ξ * q1 + ξ ^ 2 * q2 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    obtain ⟨a1, a2, rfl⟩ := Ideal.mem_span_pair.mp ha
    obtain ⟨b1, b2, rfl⟩ := Ideal.mem_span_pair.mp hb
    exact ⟨a1 * b1, a1 * b2 + a2 * b1, a2 * b2, by ring⟩
  · rintro x y ⟨p0, p1, p2, rfl⟩ ⟨q0, q1, q2, rfl⟩
    exact ⟨p0 + q0, p1 + q1, p2 + q2, by ring⟩

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetMatrix_apply {n m : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (g : Fin m → S) (ss : Fin m → WittVector p O) (a : Fin m)
    (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg g ss a i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (g a) i - ss a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg (C.equation p) i := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jet_decomposition {n c : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O)
    (J J' : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j' J')
    (c0 : WittVector p O) (η : Fin n → WittVector p O)
    (hη : ∀ i, η i ∈ Ideal.span ({c0, j (C.equation p)} : Set (WittVector p O)))
    (ht : ∀ i, j (C.coord i) = j' (C.coord i) + j' (C.logCoordOrOne i) * η i)
    (hd : ∀ s, j s - j' s ∈ Ideal.span ({c0, j (C.equation p)} : Set (WittVector p O)))
    (g : Fin c → S) (ss' col' : Fin c → WittVector p O) (hdec' : ∀ a, j' (g a) = col' a + ss' a * j' (C.equation p)) :
    ∃ (aa bb : Fin n → WittVector p O) (q0 ss : Fin c → WittVector p O),
      (∀ a, j (g a) = (col' a + c0 * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * aa i + c0 ^ 2 * q0 a) + ss a * j (C.equation p)) ∧
      ∀ a k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J g ss a k -
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' * ((1 : Matrix (Fin n) (Fin n) (WittVector p O)) - Matrix.of fun i k => bb i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k)) a k ∈
          Ideal.span ({c0, j (C.equation p)} : Set (WittVector p O)) := by
  set 𝔞 := Ideal.span ({c0, j (C.equation p)} : Set (WittVector p O)) with h𝔞
  set ξ := j (C.equation p)
  have hab : ∀ i, ∃ x y, x * c0 + y * ξ = η i := fun i => Ideal.mem_span_pair.mp (hη i)
  choose aa bb hηab using hab
  have hTL := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.taylor_first_order C j j' J' hJ' 𝔞 η hη ht hd s
  obtain ⟨e0, e1, e2, hE⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.eq_of_mem_span_pair_sq c0 ξ _ (hTL (C.equation p))
  have hG : ∀ a, ∃ q0 q1 q2, j (g a) - j' (g a) - ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (g a) i * η i =
      c0 ^ 2 * q0 + c0 * ξ * q1 + ξ ^ 2 * q2 := fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.eq_of_mem_span_pair_sq c0 ξ _ (hTL (g a))
  choose q0g q1g q2g hq using hG
  refine ⟨aa, bb, fun a => q0g a - ss' a * e0,
    fun a => ss' a + ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * bb i + c0 * (q1g a - ss' a * e1) + ξ * (q2g a - ss' a * e2), ?_, ?_⟩
  · intro a
    have hsum : ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (g a) i * η i - ss' a * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (C.equation p) i * η i =
        c0 * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * aa i + ξ * ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * bb i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hηab i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetMatrix_apply]; ring
    linear_combination hq a + hdec' a - ss' a * hE + hsum
  · intro a k
    have hmul : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' * ((1 : Matrix (Fin n) (Fin n) (WittVector p O)) - Matrix.of fun i k => bb i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k)) a k =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a k - (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * bb i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
      refine congrArg (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a k - x) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [Matrix.of_apply]; ring
    rw [hmul]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetMatrix_apply]
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (g a) k - (ss' a + ∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * bb i + c0 * (q1g a - ss' a * e1) +
        ξ * (q2g a - ss' a * e2)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k -
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (g a) k - ss' a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (C.equation p) k - (∑ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C J' g ss' a i * bb i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k) =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (g a) k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (g a) k) - ss' a * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J' (C.equation p) k) -
          (c0 * ((q1g a - ss' a * e1) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k) + ξ * ((q2g a - ss' a * e2) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k)) := by ring
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.jetMatrix_apply] at e
    rw [e]
    have hc0 : c0 ∈ 𝔞 := Ideal.subset_span (by simp)
    have hξ : ξ ∈ 𝔞 := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    refine sub_mem (sub_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.linearPart_sub_mem C j j' J J' hJ hJ' 𝔞 hd _ k)
      (Ideal.mul_mem_left _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.linearPart_sub_mem C j j' J J' hJ hJ' 𝔞 hd _ k)))
      (add_mem (Ideal.mul_mem_right _ _ hc0) (Ideal.mul_mem_right _ _ hξ))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.JetDecomposition
