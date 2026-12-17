import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSteps
section

open scoped Classical

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements (τ : Finset (ℕ → ℚ)) (w : ℕ → ℚ) (ε : ℚ)
    (m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)) (p : (ℕ → ℚ) × Finset (ℕ → ℚ)) :
    Finset ((ℕ → ℚ) × Finset (ℕ → ℚ)) :=
  if τ ⊆ p.2 then τ.image (fun v => (p.1 + ε • m p v, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 w v)) else {p}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision (P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))) (τ : Finset (ℕ → ℚ)) (w : ℕ → ℚ) (ε : ℚ)
    (m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)) : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ)) :=
  P.biUnion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements τ w ε m)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_starSubdivision {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} {τ : Finset (ℕ → ℚ)} {w : ℕ → ℚ} {ε : ℚ}
    {m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)} {q : (ℕ → ℚ) × Finset (ℕ → ℚ)} :
    q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision P τ w ε m ↔ ∃ p ∈ P, (¬ τ ⊆ p.2 ∧ q = p) ∨
      (τ ⊆ p.2 ∧ ∃ v ∈ τ, q = (p.1 + ε • m p v, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 w v)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starSubdivision _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starReplacements
  simp only [Finset.mem_biUnion]
  refine exists_congr (fun p => and_congr_right (fun _ => ?_))
  split_ifs with h
  · simp only [Finset.mem_image, h, true_and, not_true_eq_false, false_and, false_or]
    exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩, fun ⟨v, hv, e⟩ => ⟨v, hv, e.symm⟩⟩
  · simp [h]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (g0 : (ℕ → ℚ) → ℚ) (P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))) (τ : Finset (ℕ → ℚ))
    (a : (ℕ → ℚ) → ℚ) (ε : ℚ) (m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)) : Prop where
  isCompatibleResolution : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P
  support_nonempty : τ.Nonempty
  weights_mem_Ioo : ∀ x ∈ τ, 0 < a x ∧ a x < 1
  weightedSum_mem_lattice : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∈ c.dualLattice
  weightedSum_coord_pos : ∀ j ∈ c.support, 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a j
  exists_cell_superset : ∃ p ∈ P, τ ⊆ p.2
  dualForm_spec : ∀ p ∈ P, τ ⊆ p.2 → ∀ v ∈ τ, ∀ s ∈ p.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) s = if s = v then (a v)⁻¹ else 0
  step_pos : 0 < ε
  step_small_on_rays : ∀ p ∈ P, τ ⊆ p.2 → ∀ v ∈ τ, ∀ q ∈ P, ∀ r ∈ q.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r →
    ε * |_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) r| < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r
  step_small_at_center : ∀ p ∈ P, ¬ τ ⊆ p.2 → ∀ q ∈ P, τ ⊆ q.2 → ε < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a)

section

variable {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} {τ : Finset (ℕ → ℚ)}
  {a : (ℕ → ℚ) → ℚ} {ε : ℚ} {m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.weightedSum_mem_positive (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∈ c.positiveOrthant := by
  obtain ⟨p, hp, hτp⟩ := S.exists_cell_superset
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_subset_positiveCone c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell (S.isCompatibleResolution.isCell p hp))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_mono hτp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_mem_positiveSpan (fun x hx => (S.weights_mem_Ioo x hx).1)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.weightedSum_mem_positiveSpan_cell (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hτp : τ ⊆ p.2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan p.2 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_mono hτp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_mem_positiveSpan (fun x hx => (S.weights_mem_Ioo x hx).1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.linearForm_moved (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : τ ⊆ p.2)
    {v : ℕ → ℚ} (hv : v ∈ τ) {s : ℕ → ℚ} (hs : s ∈ p.2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (p.1 + ε • m p v) s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 s + ε * (if s = v then (a v)⁻¹ else 0) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_add_smul, S.dualForm_spec p hp hτp v hv s hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.linearForm_moved_erase (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : τ ⊆ p.2)
    {v : ℕ → ℚ} (hv : v ∈ τ) {s : ℕ → ℚ} (hs : s ∈ p.2.erase v) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (p.1 + ε • m p v) s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 s := by
  rw [S.linearForm_moved hp hτp hv (Finset.mem_of_mem_erase hs), if_neg (Finset.ne_of_mem_erase hs), mul_zero, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.linearForm_moved_weightedSum (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : τ ⊆ p.2)
    {v : ℕ → ℚ} (hv : v ∈ τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (p.1 + ε • m p v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) + ε := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_add_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_weightedSum_eq_one hv (S.weights_mem_Ioo v hv).1 (fun s hs => S.dualForm_spec p hp hτp v hv s (hτp hs)), mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.moved_ray_le (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m) {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : τ ⊆ p.2)
    {v : ℕ → ℚ} (hv : v ∈ τ) {q : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hq : q ∈ P) {r : ℕ → ℚ} (hr : r ∈ q.2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (p.1 + ε • m p v) r ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (p.1 + ε • m p v) r → r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) := by
  obtain ⟨hle, heq⟩ := S.isCompatibleResolution.ray_compat p hp q hq r hr
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_add_smul]
  rcases hle.lt_or_eq with hlt | he
  · have h1 := S.step_small_on_rays p hp hτp v hv q hq r hr hlt
    have h2 : -(ε * |_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) r|) ≤ ε * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) r := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) S.step_pos.le
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r + ε * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) r := by linarith
    exact ⟨h3.le, fun h => absurd h h3.ne⟩
  · have hrp := heq he
    rw [S.dualForm_spec p hp hτp v hv r hrp]
    by_cases hrv : r = v
    · rw [if_pos hrv]
      have : 0 < ε * (a v)⁻¹ := mul_pos S.step_pos (inv_pos.mpr (S.weights_mem_Ioo v hv).1)
      have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r + ε * (a v)⁻¹ := by linarith
      exact ⟨h3.le, fun h => absurd h h3.ne⟩
    · rw [if_neg hrv, mul_zero, add_zero]
      exact ⟨he.le, fun _ => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrv, hrp⟩)⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSteps
