import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.UnitWeights
section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm (A : Finset ℕ) (H : ℚ) (j : ℕ) (l : ℕ → ℚ) : ℕ → ℚ :=
  fun i => if i = j then H - ∑ i' ∈ A.erase j, l i' else l i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight (A : Finset ℕ) : ℕ → ℚ := fun i => if i ∈ A then 1 else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm {A : Finset ℕ} {j : ℕ} (hj : j ∈ A) (H : ℚ) (l t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm A H j l) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (A.erase j) l t + (H - ∑ i ∈ A.erase j, l i) * t j := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  rw [← Finset.add_sum_erase A _ hj, add_comm]
  congr 1
  · exact Finset.sum_congr rfl (fun i hi => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm, Finset.ne_of_mem_erase hi])
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_unitWeight {A : Finset ℕ} {j : ℕ} (hj : j ∈ A) (H : ℚ) (l : ℕ → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm A H j l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight A) = H := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm hj]
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (A.erase j) l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight A) = ∑ i ∈ A.erase j, l i :=
    Finset.sum_congr rfl (fun i hi => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, Finset.mem_of_mem_erase hi])
  rw [this]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hj]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound (A : Finset ℕ) (F : ℕ → Finset (ℕ → ℚ)) : ℚ := ∑ k ∈ A, ∑ l ∈ F k, ∑ i ∈ A, |l i|

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sum_abs_le_coefficientBound {A : Finset ℕ} {F : ℕ → Finset (ℕ → ℚ)} {j : ℕ} (hj : j ∈ A) {l : ℕ → ℚ} (hl : l ∈ F j) :
    ∑ i ∈ A, |l i| ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound A F := by
  have h1 : ∑ i ∈ A, |l i| ≤ ∑ l' ∈ F j, ∑ i ∈ A, |l' i| :=
    Finset.single_le_sum (f := fun l' : ℕ → ℚ => ∑ i ∈ A, |l' i|)
      (fun l' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hl
  have h2 : ∑ l' ∈ F j, ∑ i ∈ A, |l' i| ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound A F :=
    Finset.single_le_sum (f := fun k : ℕ => ∑ l' ∈ F k, ∑ i ∈ A, |l' i|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))) hj
  exact le_trans h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.abs_coeff_le_coefficientBound {A : Finset ℕ} {F : ℕ → Finset (ℕ → ℚ)} {j : ℕ} (hj : j ∈ A) {l : ℕ → ℚ} (hl : l ∈ F j)
    {i : ℕ} (hi : i ∈ A) : |l i| ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound A F :=
  le_trans (Finset.single_le_sum (f := fun i => |l i|) (fun i _ => abs_nonneg _) hi) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sum_abs_le_coefficientBound hj hl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.abs_sum_erase_le_coefficientBound {A : Finset ℕ} {F : ℕ → Finset (ℕ → ℚ)} {j : ℕ} (hj : j ∈ A) {l : ℕ → ℚ} (hl : l ∈ F j) :
    |∑ i ∈ A.erase j, l i| ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound A F :=
  le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j A) (fun i _ _ => abs_nonneg _))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sum_abs_le_coefficientBound hj hl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound_nonneg (A : Finset ℕ) (F : ℕ → Finset (ℕ → ℚ)) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound A F :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.update_zero_mem_positive {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {b : ℕ → ℚ} (hb : b ∈ c.positiveOrthant) {j : ℕ} (hj : j ∈ c.support) :
    Function.update b j 0 ∈ c.positiveOrthant := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · rw [Function.update_of_ne (fun h => hi (by rw [h]; exact hj))]; exact hb.1 i hi
  · by_cases h : i = j
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hb.2 i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_lt_tent {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {bd : (ℕ → ℚ) → ℚ} {F : ℕ → Finset (ℕ → ℚ)}
    (H1 : ∀ j ∈ c.support, ∀ l ∈ F j, ∀ b ∈ c.positiveOrthant, b j = 0 → bd b ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b)
    (H2 : ∀ j ∈ c.support, ∀ b ∈ c.positiveOrthant, b j = 0 → ∃ l ∈ F j, bd b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b)
    {H : ℚ} (hH : 2 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound c.support F + 1 ≤ H) {j : ℕ} (hj : j ∈ c.support) {l : ℕ → ℚ} (hl : l ∈ F j)
    {b : ℕ → ℚ} (hb : b ∈ c.positiveOrthant) {j0 : ℕ} (hj0 : j0 ∈ c.support) (hb0 : b j0 = 0) (hbj : b j ≠ 0) :
    bd b < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l) b := by
  have hne : j0 ≠ j := fun h => hbj (h ▸ hb0)
  set b' := Function.update b j 0 with hb'
  have hb'P : b' ∈ c.positiveOrthant := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.update_zero_mem_positive hb hj
  have hb'j : b' j = 0 := by simp [b']
  have hb'j0 : b' j0 = 0 := by rw [hb', Function.update_of_ne hne]; exact hb0
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b' :=
    Finset.sum_congr rfl (fun i hi => by rw [hb', Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have s1 := H1 j hj l hl b' hb'P hb'j
  obtain ⟨l'', hl'', e2⟩ := H2 j0 hj0 b' hb'P hb'j0
  have s3 := H1 j0 hj0 l'' hl'' b hb hb0
  have hjm : j ∈ c.support.erase j0 := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
  have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j0) l'' b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j0) l'' b' + l'' j * b j := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
    rw [← Finset.add_sum_erase _ _ hjm, ← Finset.add_sum_erase _ _ hjm]
    have : ∑ i ∈ (c.support.erase j0).erase j, l'' i * b i = ∑ i ∈ (c.support.erase j0).erase j, l'' i * b' i :=
      Finset.sum_congr rfl (fun i hi => by rw [hb', Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    rw [this, hb'j]
    ring
  have hbpos : 0 < b j := lt_of_le_of_ne (hb.2 j) (Ne.symm hbj)
  have c1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.abs_sum_erase_le_coefficientBound hj hl
  have c2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.abs_coeff_le_coefficientBound hj0 hl'' hj
  have c3 : ∑ i ∈ c.support.erase j, l i + l'' j + 1 ≤ H := by
    have := le_abs_self (∑ i ∈ c.support.erase j, l i); have := le_abs_self (l'' j); linarith
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm hj, e1]
  have key : 0 < (H - ∑ i ∈ c.support.erase j, l i - l'' j) * b j := mul_pos (by linarith) hbpos
  nlinarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_le_tent_and_eq_iff {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {bd : (ℕ → ℚ) → ℚ} {F : ℕ → Finset (ℕ → ℚ)}
    (H1 : ∀ j ∈ c.support, ∀ l ∈ F j, ∀ b ∈ c.positiveOrthant, b j = 0 → bd b ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b)
    (H2 : ∀ j ∈ c.support, ∀ b ∈ c.positiveOrthant, b j = 0 → ∃ l ∈ F j, bd b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b)
    {H : ℚ} (hH : 2 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound c.support F + 1 ≤ H) {j : ℕ} (hj : j ∈ c.support) {l : ℕ → ℚ} (hl : l ∈ F j)
    {b : ℕ → ℚ} (hb : b ∈ c.positiveOrthant) {j0 : ℕ} (hj0 : j0 ∈ c.support) (hb0 : b j0 = 0) :
    bd b ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l) b ∧
      (bd b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l) b ↔ b j = 0 ∧ bd b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b) := by
  by_cases hbj : b j = 0
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm hj, hbj, mul_zero, add_zero]
    exact ⟨H1 j hj l hl b hb hbj, ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩⟩
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_lt_tent H1 H2 hH hj hl hb hj0 hb0 hbj
    exact ⟨this.le, ⟨fun h => absurd h this.ne, fun h => absurd h.1 hbj⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.UnitWeights
