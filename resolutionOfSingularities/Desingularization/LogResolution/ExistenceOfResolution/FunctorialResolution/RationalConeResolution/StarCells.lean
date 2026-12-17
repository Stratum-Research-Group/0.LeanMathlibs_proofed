import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
section

open scoped Classical

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport (R0 : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) : Finset (ℕ → ℚ) := R0.filter (fun r => 0 < a r)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn (τ : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) : (ℕ → ℚ) → ℚ := fun x => if x ∈ τ then a x else 0

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum (τ : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) : ℕ → ℚ := ∑ x ∈ τ, a x • x

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell (R : Finset (ℕ → ℚ)) (w v : ℕ → ℚ) : Finset (ℕ → ℚ) := insert w (R.erase v)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport_subset (R0 : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a ⊆ R0 := Finset.filter_subset _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.pos_of_mem_positiveSupport {R0 : Finset (ℕ → ℚ)} {a : (ℕ → ℚ) → ℚ} {v : ℕ → ℚ} (hv : v ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) : 0 < a v :=
  (Finset.mem_filter.mp hv).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_smul_eq_weightedSum_positiveSupport {R0 : Finset (ℕ → ℚ)} {a : (ℕ → ℚ) → ℚ} (ha : ∀ r, 0 ≤ a r) :
    ∑ r ∈ R0, a r • r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) a := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with h
  · rfl
  · rw [le_antisymm (not_lt.mp h) (ha r), zero_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_weightsOn_smul {τ R : Finset (ℕ → ℚ)} (a : (ℕ → ℚ) → ℚ) (h : τ ⊆ R) :
    ∑ x ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a x • x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_mem_positiveSpan {τ : Finset (ℕ → ℚ)} {a : (ℕ → ℚ) → ℚ} (ha : ∀ v ∈ τ, 0 < a v) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan τ :=
  ⟨a, fun v hv => (ha v hv).le, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_weightedSum (A : Finset ℕ) (l : ℕ → ℚ) (τ : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) = ∑ x ∈ τ, a x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul A l τ a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_coord_pos {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R0 : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R0)
    (hbd : ∀ R' ⊆ R0, (∃ j ∈ c.support, ∀ r ∈ R', r j = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R') {a : (ℕ → ℚ) → ℚ}
    (ha : ∀ r, 0 ≤ a r ∧ a r < 1) (htau : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a).Nonempty) (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) a ∈ c.dualLattice) :
    ∀ j ∈ c.support, 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) a j := by
  intro j hj
  have hnn : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a, 0 ≤ a x * x j := fun x hx =>
    mul_nonneg (ha x).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell hc x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport_subset R0 a hx)).2 j)
  have hwj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) a j = ∑ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a, a x * x j := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum, Finset.sum_apply]
  by_contra hle
  have hz : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a, x j = 0 := by
    intro x hx
    have h0 : ∑ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a, a x * x j = 0 :=
      le_antisymm (by rw [← hwj]; exact not_lt.mp hle) (Finset.sum_nonneg hnn)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 x hx
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.pos_of_mem_positiveSupport hx).ne'
    · exact h
  have hnb := hbd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport_subset R0 a) ⟨j, hj, hz⟩
  obtain ⟨n, hn⟩ := hnb _ hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_mem_positiveSpan (fun v hv => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.pos_of_mem_positiveSupport hv))
  obtain ⟨x, hx⟩ := htau
  have hli : LinearIndependent ℚ (fun r : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) => (r : ℕ → ℚ)) :=
    hc.2.2.comp (fun r : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport R0 a) => (⟨r.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport_subset R0 a r.2⟩ : R0))
      (by intro r s h; apply Subtype.ext; have := congrArg Subtype.val h; simpa using this)
  have hcu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coeff_eq_of_linearIndependent hli (a := a) (b := fun r => (n r : ℚ)) hn x hx
  have hax := ha x
  have hpx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.pos_of_mem_positiveSupport hx
  rw [hcu] at hax hpx
  have h1 : (0 : ℚ) < n x := hpx
  have h2 : (n x : ℚ) < 1 := hax.2
  have h3 : 0 < n x := by exact_mod_cast h1
  have h4 : n x < 1 := by exact_mod_cast h2
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
