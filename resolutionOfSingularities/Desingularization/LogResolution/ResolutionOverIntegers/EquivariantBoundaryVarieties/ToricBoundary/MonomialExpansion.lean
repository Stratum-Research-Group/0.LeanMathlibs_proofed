import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonarchimedeanNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FinsetMonomialSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}

structure HasMonomialExpansions (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Prop where
  memQ : ∀ q ∈ Q, unitMonomial e q ∈ R
  exp : ∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K),
    IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q
  dd : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q,
    unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E
  ff : ∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E)
  gauss : ∀ W : (Fin r → ℤ) → ℝ, (∀ q ∈ Q, 0 < W q) → (∀ q ∈ Q, W q ≤ 1) →
    (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → W q = 1) → (∀ a ∈ Q, ∀ b ∈ Q, W (a + b) = W a * W b) →
    ∀ (s s' s'' : Finset (Fin r → ℤ)) (h h' h'' : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h → IsReducedMonomialExpansion R e Q s' h' →
      IsReducedMonomialExpansion R e Q s'' h'' →
      (∑ q ∈ s, unitMonomial e q * h q) * (∑ q ∈ s', unitMonomial e q * h' q) = ∑ q ∈ s'', unitMonomial e q * h'' q →
      ∀ x0 ∈ s, (∀ q ∈ s, W q ≤ W x0) → ∀ y0 ∈ s', (∀ q ∈ s', W q ≤ W y0) → ∃ q ∈ s'', W x0 * W y0 ≤ W q

structure IsMonomialWeight (R : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ)
    (W : (Fin r → ℤ) → ℝ) : Prop where
  pos : ∀ q ∈ Q, 0 < W q
  le1 : ∀ q ∈ Q, W q ≤ 1
  unit : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → W q = 1
  mul : ∀ a ∈ Q, ∀ b ∈ Q, W (a + b) = W a * W b

noncomputable def maxWeight (s : Finset (Fin r → ℤ)) (W : (Fin r → ℤ) → ℝ) : ℝ := s.fold max 0 W

theorem le_maxWeight {s : Finset (Fin r → ℤ)} {W : (Fin r → ℤ) → ℝ} {q : Fin r → ℤ} (hq : q ∈ s) : W q ≤ maxWeight s W :=
  (Finset.le_fold_max _).2 (Or.inr ⟨q, hq, le_rfl⟩)

theorem maxWeight_nonneg (s : Finset (Fin r → ℤ)) (W : (Fin r → ℤ) → ℝ) : 0 ≤ maxWeight s W :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem maxWeight_le {s : Finset (Fin r → ℤ)} {W : (Fin r → ℤ) → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ q ∈ s, W q ≤ t) :
    maxWeight s W ≤ t :=
  (Finset.fold_max_le _).2 ⟨ht, h⟩

theorem exists_maxWeight_eq {s : Finset (Fin r → ℤ)} {W : (Fin r → ℤ) → ℝ} (hs : s.Nonempty) (h0 : ∀ q ∈ s, 0 ≤ W q) :
    ∃ x ∈ s, maxWeight s W = W x ∧ ∀ q ∈ s, W q ≤ W x := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s W hs
  exact ⟨x, hx, le_antisymm (maxWeight_le (h0 x hx) hmax) (le_maxWeight hx), hmax⟩

theorem maxWeight_singleton (a : Fin r → ℤ) {W : (Fin r → ℤ) → ℝ} (ha : 0 ≤ W a) : maxWeight {a} W = W a :=
  le_antisymm (maxWeight_le ha (fun q hq => by rw [Finset.mem_singleton.1 hq])) (le_maxWeight (Finset.mem_singleton_self a))

def nonUnitExponents (R : Subalgebra k K) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Set (Fin r → ℤ) :=
  {q | q ∈ Q ∧ unitMonomial e q ∈ nonUnitsIn R}

theorem isMonoidIdeal_nonUnitExponents (hR : HasMonomialExpansions R Q e) : IsMonoidIdeal Q (nonUnitExponents R Q e) := by
  refine ⟨fun q hq => hq.1, ?_⟩
  rintro q ⟨hqQ, hqN⟩ b hb
  refine ⟨Q.add_mem hqQ hb, ?_, fun hu => hqN.2 ?_⟩
  · rw [unitMonomial_add]; exact R.mul_mem (hR.memQ q hqQ) (hR.memQ b hb)
  · refine ⟨hqN.1, unitMonomial_ne_zero q, ?_⟩
    have : (unitMonomial e q)⁻¹ = unitMonomial e b * (unitMonomial e (q + b))⁻¹ := by
      rw [unitMonomial_add, mul_inv, ← mul_assoc, mul_comm (unitMonomial e b), mul_assoc, mul_inv_cancel₀ (unitMonomial_ne_zero b),
        mul_one]
    rw [this]; exact R.mul_mem (hR.memQ b hb) hu.2.2

theorem nonunitMonomialIdeal_eq_monomialSpanOfSet : nonunitMonomialIdeal R e Q = monomialSpanOfSet R e (nonUnitExponents R Q e) := by
  unfold nonunitMonomialIdeal monomialSpanOfSet
  congr 1
  ext f
  constructor
  · rintro ⟨q, hq, rfl, hn⟩; exact ⟨q, ⟨hq, hn⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hn⟩, rfl⟩; exact ⟨q, hq, rfl, hn⟩

theorem one_not_mem_nonunitMonomialIdeal (hR : HasMonomialExpansions R Q e) : (1 : K) ∉ nonunitMonomialIdeal R e Q := by
  rw [nonunitMonomialIdeal_eq_monomialSpanOfSet, ← unitMonomial_zero (e := e), hR.dd _ (isMonoidIdeal_nonUnitExponents hR) 0 Q.zero_mem]
  rintro ⟨b, hb, hbu, -, hbn⟩
  rw [zero_add] at hbn
  exact hbn.2 hbu

theorem isReducedMonomialExpansion_singleton (hR : HasMonomialExpansions R Q e) {a : Fin r → ℤ} (ha : a ∈ Q) :
    IsReducedMonomialExpansion R e Q {a} (fun _ => 1) ∧ unitMonomial e a = ∑ q ∈ ({a} : Finset (Fin r → ℤ)), unitMonomial e q * (fun _ => (1 : K)) q := by
  refine ⟨⟨by simpa using ha, fun q hq q' hq' _ => by rw [Finset.mem_singleton.1 hq, Finset.mem_singleton.1 hq'],
    fun q _ => ⟨R.one_mem, one_not_mem_nonunitMonomialIdeal hR⟩⟩, by simp⟩

theorem maxWeight_le_maxWeight_of_sum_eq (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W)
    {s s' : Finset (Fin r → ℤ)} {h h' : (Fin r → ℤ) → K} (hE : IsReducedMonomialExpansion R e Q s h) (hE' : IsReducedMonomialExpansion R e Q s' h')
    (heq : ∑ q ∈ s, unitMonomial e q * h q = ∑ q ∈ s', unitMonomial e q * h' q) (hs : s.Nonempty) : maxWeight s W ≤ maxWeight s' W := by
  obtain ⟨x, hx, hxe, hxm⟩ := exists_maxWeight_eq hs (fun q hq => (hW.pos q (hE.1 hq)).le)
  obtain ⟨h1, h1e⟩ := isReducedMonomialExpansion_singleton hR Q.zero_mem
  have hprod : (∑ q ∈ s, unitMonomial e q * h q) * (∑ q ∈ ({0} : Finset (Fin r → ℤ)), unitMonomial e q * (fun _ => (1 : K)) q) =
      ∑ q ∈ s', unitMonomial e q * h' q := by
    rw [← h1e, unitMonomial_zero, mul_one, heq]
  obtain ⟨q, hq, hqW⟩ := hR.gauss W hW.pos hW.le1 hW.unit hW.mul s {0} s' h _ h' hE h1 hE' hprod x hx hxm 0
    (Finset.mem_singleton_self 0) (fun q hq => by rw [Finset.mem_singleton.1 hq])
  have hW0 : W 0 = 1 := hW.unit 0 Q.zero_mem (by rw [unitMonomial_zero]; exact isUnitIn_one R)
  rw [hW0, mul_one] at hqW
  rw [hxe]; exact hqW.trans (le_maxWeight hq)
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
