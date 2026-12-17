import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialExpansion
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}

noncomputable def gaussNorm (hR : HasMonomialExpansions R Q e) (W : (Fin r → ℤ) → ℝ) (f : K) : ℝ := by
  classical
  exact if h : f ∈ R ∧ f ≠ 0 then maxWeight (hR.exp f h.1 h.2).choose W else 0

theorem gaussNorm_zero (hR : HasMonomialExpansions R Q e) (W : (Fin r → ℤ) → ℝ) : gaussNorm hR W 0 = 0 := by
  unfold gaussNorm
  rw [dif_neg (fun h => h.2 rfl)]

theorem exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight (hR : HasMonomialExpansions R Q e) (W : (Fin r → ℤ) → ℝ) {f : K} (hf : f ∈ R) (hf0 : f ≠ 0) :
    ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q ∧
      gaussNorm hR W f = maxWeight s W := by
  obtain ⟨h, hE, hfe⟩ := (hR.exp f hf hf0).choose_spec
  refine ⟨_, h, hE, hfe, ?_⟩
  unfold gaussNorm
  rw [dif_pos ⟨hf, hf0⟩]

theorem sum_mem_of_isReducedMonomialExpansion (hR : HasMonomialExpansions R Q e) {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K} (hE : IsReducedMonomialExpansion R e Q s h) :
    (∑ q ∈ s, unitMonomial e q * h q) ∈ R :=
  Subalgebra.sum_mem _ (fun q hq => R.mul_mem (hR.memQ q (hE.1 hq)) (hE.2.2 q hq).1)

theorem nonempty_of_sum_ne_zero {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K} (hf0 : (∑ q ∈ s, unitMonomial e q * h q) ≠ 0) :
    s.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact hf0 (by simp)

theorem gaussNorm_sum_eq_maxWeight (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) {s : Finset (Fin r → ℤ)}
    {h : (Fin r → ℤ) → K} (hE : IsReducedMonomialExpansion R e Q s h) (hf0 : (∑ q ∈ s, unitMonomial e q * h q) ≠ 0) :
    gaussNorm hR W (∑ q ∈ s, unitMonomial e q * h q) = maxWeight s W := by
  obtain ⟨s0, h0, hE0, hfe, hN⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W (sum_mem_of_isReducedMonomialExpansion hR hE) hf0
  rw [hN]
  refine le_antisymm (maxWeight_le_maxWeight_of_sum_eq hR hW hE0 hE hfe.symm ?_) (maxWeight_le_maxWeight_of_sum_eq hR hW hE hE0 hfe (nonempty_of_sum_ne_zero hf0))
  rw [hfe] at hf0
  exact nonempty_of_sum_ne_zero hf0

def weightLeSet (Q : AddSubmonoid (Fin r → ℤ)) (W : (Fin r → ℤ) → ℝ) (t : ℝ) : Set (Fin r → ℤ) := {q | q ∈ Q ∧ W q ≤ t}

theorem isMonoidIdeal_weightLeSet {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) (t : ℝ) : IsMonoidIdeal Q (weightLeSet Q W t) := by
  refine ⟨fun q hq => hq.1, ?_⟩
  rintro q ⟨hqQ, hq⟩ b hb
  refine ⟨Q.add_mem hqQ hb, ?_⟩
  rw [hW.mul q hqQ b hb]
  have h1 := hW.le1 b hb
  have h2 := (hW.pos q hqQ).le
  nlinarith

theorem unitMonomial_mul_mem_monomialSpanOfSet {W : (Fin r → ℤ) → ℝ} {t : ℝ} {q : Fin r → ℤ} (hq : q ∈ Q) (hqt : W q ≤ t) {c : K}
    (hc : c ∈ R) : unitMonomial e q * c ∈ monomialSpanOfSet R e (weightLeSet Q W t) := by
  unfold monomialSpanOfSet spanIn
  have : unitMonomial e q * c = (⟨c, hc⟩ : R) • unitMonomial e q := by
    show _ = c * unitMonomial e q
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, ⟨hq, hqt⟩, rfl⟩)

theorem sum_mem_monomialSpanOfSet_weightLeSet {W : (Fin r → ℤ) → ℝ} {s : Finset (Fin r → ℤ)}
    {h : (Fin r → ℤ) → K} (hE : IsReducedMonomialExpansion R e Q s h) {t : ℝ} (ht : ∀ q ∈ s, W q ≤ t) :
    (∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e (weightLeSet Q W t) := by
  unfold monomialSpanOfSet spanIn
  exact Submodule.sum_mem _ (fun q hq => unitMonomial_mul_mem_monomialSpanOfSet (hE.1 hq) (ht q hq) (hE.2.2 q hq).1)

theorem gaussNorm_le_of_mem_monomialSpanOfSet (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) {f : K} (hf : f ∈ R)
    (hf0 : f ≠ 0) {t : ℝ} (ht : 0 ≤ t) (hm : f ∈ monomialSpanOfSet R e (weightLeSet Q W t)) : gaussNorm hR W f ≤ t := by
  obtain ⟨s, h, hE, hfe, hN⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hf hf0
  rw [hN]
  rw [hfe] at hm
  have hall := (hR.ff _ (isMonoidIdeal_weightLeSet hW t) s h hE).1 hm
  refine maxWeight_le ht (fun q hq => ?_)
  obtain ⟨b, hb, hbu, hqb⟩ := (hR.dd _ (isMonoidIdeal_weightLeSet hW t) q (hE.1 hq)).1 (hall q hq)
  have := hqb.2
  rwa [hW.mul q (hE.1 hq) b hb, hW.unit b hb hbu, mul_one] at this

theorem le_gaussNorm_of_isReducedMonomialExpansion (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) {s : Finset (Fin r → ℤ)}
    {h : (Fin r → ℤ) → K} (hE : IsReducedMonomialExpansion R e Q s h) (hf0 : (∑ q ∈ s, unitMonomial e q * h q) ≠ 0) {q : Fin r → ℤ}
    (hq : q ∈ s) : W q ≤ gaussNorm hR W (∑ q ∈ s, unitMonomial e q * h q) := by
  rw [gaussNorm_sum_eq_maxWeight hR hW hE hf0]
  exact le_maxWeight hq

theorem gaussNorm_unitMonomial (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) {a : Fin r → ℤ} (ha : a ∈ Q) :
    gaussNorm hR W (unitMonomial e a) = W a := by
  obtain ⟨hE, he⟩ := isReducedMonomialExpansion_singleton hR ha
  have h0 : (∑ q ∈ ({a} : Finset (Fin r → ℤ)), unitMonomial e q * (fun _ => (1 : K)) q) ≠ 0 := by
    rw [← he]
    exact unitMonomial_ne_zero a
  rw [he, gaussNorm_sum_eq_maxWeight hR hW hE h0, maxWeight_singleton a (hW.pos a ha).le]
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
