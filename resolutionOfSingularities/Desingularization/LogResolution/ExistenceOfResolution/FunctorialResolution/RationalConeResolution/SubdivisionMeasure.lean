import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSubdivisionCompatibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Multiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarStepExistence
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.SubdivisionMeasure
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_biUnion_le_sum_sum {ι β : Type*} [DecidableEq β] (s : Finset ι) (t : ι → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_image_le_sum_comp {β γ : Type*} [DecidableEq γ] (s : Finset β) (g : β → γ) (f : γ → ℕ) :
    ∑ x ∈ s.image g, f x ≤ ∑ i ∈ s, f (g i) := by
  rw [← Finset.biUnion_singleton]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_biUnion_le_sum_sum s _ f).trans (le_of_eq ?_)
  simp

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity (D : ℕ) (A : Finset ℕ) (R : Finset (ℕ → ℚ)) : ℕ := (⌊(D : ℚ) ^ A.card * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity A R⌋).toNat

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.subdivisionMeasure (D : ℕ) (A : Finset ℕ) (P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))) : ℕ :=
  ∑ p ∈ P, (A.card + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D A p.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity_cast {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) {D : ℕ}
    (hD : ∀ t ∈ c.dualLattice, ∀ j, ∃ z : ℤ, (D : ℚ) * t j = z) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support R : ℚ) = (D : ℚ) ^ c.support.card * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support R := by
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_int_pow_mul_multiplicity hc hD
  have h0 : (0 : ℚ) ≤ (D : ℚ) ^ c.support.card * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support R :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg D) _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_pos hc).le
  rw [hz] at h0 ⊢
  have hz0 : 0 ≤ z := by exact_mod_cast h0
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity
  rw [hz, Int.floor_intCast]
  have : ((z.toNat : ℕ) : ℚ) = ((z.toNat : ℤ) : ℚ) := rfl
  rw [this, Int.toNat_of_nonneg hz0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_compatibleResolution_measure_lt {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {D : ℕ} (hD0 : 0 < D) (hD : ∀ t ∈ c.dualLattice, ∀ j, ∃ z : ℤ, (D : ℚ) * t j = z)
    {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P)
    {p0 : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp0 : p0 ∈ P) (hnb : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c p0.2) :
    ∃ P', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.subdivisionMeasure D c.support P' < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.subdivisionMeasure D c.support P := by
  obtain ⟨τ, a, ε, m, hτ0, S⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_isStarStep G hp0 hnb
  refine ⟨_, S.isCompatibleResolution_starSubdivision, ?_⟩
  set d := c.support.card
  have hlt : ∀ p ∈ P, τ ⊆ p.2 → ∀ v ∈ τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support p.2 := by
    intro p hp hτp v hv
    have hc := G.isCell p hp
    obtain ⟨hc', hmult⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isLatticeCell_starCell hc hτp S.weights_mem_Ioo hv S.weightedSum_mem_lattice S.weightedSum_mem_positive
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity_cast hc hD
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity_cast hc' hD
    rw [hmult] at e2
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_pos hc
    have hDp : (0 : ℚ) < (D : ℚ) ^ d := pow_pos (by exact_mod_cast hD0) _
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) : ℚ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support p.2 := by
      rw [e1, e2]
      have := (S.weights_mem_Ioo v hv).2
      have h4 : a v * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support p.2 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support p.2 := by nlinarith
      exact mul_lt_mul_of_pos_left h4 hDp
    exact_mod_cast this
  have hcard : ∀ p ∈ P, τ ⊆ p.2 → τ.card ≤ d := fun p hp hτp =>
    (Finset.card_le_card hτp).trans (G.isCell p hp).1.le
  have hnew : ∀ p ∈ P, ∑ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m p, (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support q.2 ≤ (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support p.2 ∧
      (τ ⊆ p.2 → ∑ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m p, (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support q.2 < (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support p.2) := by
    intro p hp
    by_cases hτp : τ ⊆ p.2
    · have hs : ∑ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m p, (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support q.2 < (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support p.2 := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements
        rw [if_pos hτp]
        obtain ⟨v0, hv0⟩ := S.support_nonempty
        set N := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support p.2
        have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by have := hlt p hp hτp v0 hv0; omega)
        calc ∑ q ∈ τ.image (fun v => (p.1 + ε • m p v, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v)), (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support q.2
            ≤ ∑ v ∈ τ, (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_image_le_sum_comp _ _ _
          _ ≤ ∑ v ∈ τ, (d + 1) ^ (N - 1) := Finset.sum_le_sum (fun v hv =>
              Nat.pow_le_pow_right (by omega) (by have := hlt p hp hτp v hv; omega))
          _ = τ.card * (d + 1) ^ (N - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ d * (d + 1) ^ (N - 1) := Nat.mul_le_mul_right _ (hcard p hp hτp)
          _ < (d + 1) * (d + 1) ^ (N - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          _ = (d + 1) ^ N := by rw [← pow_succ']; congr 1; omega
      exact ⟨hs.le, fun _ => hs⟩
    · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements
      rw [if_neg hτp, Finset.sum_singleton]
      exact ⟨le_refl _, fun h => absurd h hτp⟩
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.subdivisionMeasure D c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m)
      ≤ ∑ p ∈ P, ∑ q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) ε m p, (d + 1) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.normalizedMultiplicity D c.support q.2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_biUnion_le_sum_sum _ _ _
    _ < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.subdivisionMeasure D c.support P := Finset.sum_lt_sum (fun p hp => (hnew p hp).1) ⟨p0, hp0, (hnew p0 hp0).2 hτ0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_compatibleResolution_generatesLatticePoints {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} (hc : c.IsAdmissible) {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))}
    (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P) : ∃ P', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P' ∧ ∀ p ∈ P', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c p.2 := by
  obtain ⟨D, hD0, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_common_denominator c hc
  suffices h : ∀ n, ∀ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.subdivisionMeasure D c.support P = n → ∃ P', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P' ∧ ∀ p ∈ P', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c p.2 from
    h _ P G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P G hn
    by_cases hall : ∀ p ∈ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c p.2
    · exact ⟨P, G, hall⟩
    · push Not at hall
      obtain ⟨p0, hp0, hnb⟩ := hall
      obtain ⟨P', G', hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_compatibleResolution_measure_lt hD0 hD G hp0 hnb
      exact ih _ (hn ▸ hlt) P' G' rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.SubdivisionMeasure
