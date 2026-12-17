import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Multiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_enumeration_of_isLatticeCell {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) :
    ∃ f : c.support → (ℕ → ℚ), Function.Injective f ∧ Finset.univ.image f = R ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support f).det ≠ 0 := by
  obtain ⟨f, hinj, hf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_injective_enumeration hc.1
  refine ⟨f, hinj, hf, ?_⟩
  have hli := hc.2.2
  rw [← hf] at hli
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.det_columnMatrix_ne_zero_of_linearIndependent ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_image_iff hinj).mp hli) (fun j k hk => ?_)
  have hfj : f j ∈ R := by rw [← hf]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell hc _ hfj).1 k hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_not_mem {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R τ : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) (hτ : τ ⊆ R) {a : (ℕ → ℚ) → ℚ}
    (ha : ∀ v ∈ τ, a v < 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∉ R := by
  intro hw
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coeff_eq_of_linearIndependent hc.2.2 (a := fun x => if x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a then 1 else 0) (b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a) (by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_weightsOn_smul a hτ]
    rw [Finset.sum_eq_single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) (fun b _ hb => by simp [hb]) (fun h => absurd hw h)]
    simp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) hw
  simp only [if_true, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn] at h
  split_ifs at h with h'
  · linarith [ha _ h']
  · norm_num at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_linearForm_interpolating {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) (y : (ℕ → ℚ) → ℚ) :
    ∃ m : ℕ → ℚ, ∀ s ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support m s = y s := by
  obtain ⟨f, hinj, hf, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_enumeration_of_isLatticeCell hc
  obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_linearForm_with_values hd (fun j => y (f j))
  refine ⟨m, fun s hs => ?_⟩
  rw [← hf] at hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
  exact hm j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_weightedSum_eq_one {A : Finset ℕ} {m : ℕ → ℚ} {τ : Finset (ℕ → ℚ)} {a : (ℕ → ℚ) → ℚ} {v : ℕ → ℚ}
    (hv : v ∈ τ) (hav : 0 < a v) (hm : ∀ s ∈ τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A m s = if s = v then (a v)⁻¹ else 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_weightedSum, Finset.sum_eq_single v (fun b hb hbv => by rw [hm b hb, if_neg hbv, mul_zero])
    (fun h => absurd hv h), hm v hv, if_pos rfl]
  exact mul_inv_cancel₀ hav.ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_pos {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support R := by
  obtain ⟨f, hinj, hf, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_enumeration_of_isLatticeCell hc
  rw [← hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_eq_abs_det hinj]
  exact abs_pos.mpr hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_int_pow_mul_multiplicity {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) {D : ℕ}
    (hD : ∀ t ∈ c.dualLattice, ∀ j, ∃ z : ℤ, (D : ℚ) * t j = z) : ∃ z : ℤ, (D : ℚ) ^ c.support.card * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support R = z := by
  obtain ⟨f, hinj, hf, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_enumeration_of_isLatticeCell hc
  have hfR : ∀ j, f j ∈ R := fun j => by rw [← hf]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_int_pow_mul_det_columnMatrix (D := D) (f := f) (fun j k => hD _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_lattice_of_isCell hc _ (hfR j)) k)
  refine ⟨|z|, ?_⟩
  rw [← hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_eq_abs_det hinj]
  have habs : (D : ℚ) ^ c.support.card * |(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support f).det| = |(D : ℚ) ^ c.support.card * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support f).det| := by
    rw [abs_mul, abs_of_nonneg (a := (D : ℚ) ^ c.support.card) (pow_nonneg (Nat.cast_nonneg D) _)]
  rw [habs, hz]
  push_cast
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.image_update_eq_insert_erase {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hinj : Function.Injective f) (j0 : A) (w : ℕ → ℚ) :
    Finset.univ.image (Function.update f j0 w) = insert w ((Finset.univ.image f).erase (f j0)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = j0
    · subst hj; left; simp
    · right
      rw [Function.update_of_ne hj]
      exact ⟨fun h => hj (hinj h), j, rfl⟩
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨j0, by simp⟩
    · have hj : j ≠ j0 := fun h => hne (h ▸ rfl)
      exact ⟨j, Function.update_of_ne hj _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.update_injective {A : Finset ℕ} {f : A → (ℕ → ℚ)} (hinj : Function.Injective f) (j0 : A) {w : ℕ → ℚ}
    (hw : ∀ j, f j ≠ w) : Function.Injective (Function.update f j0 w) := by
  intro x y h
  by_cases hx : x = j0 <;> by_cases hy : y = j0
  · rw [hx, hy]
  · subst hx; rw [Function.update_self, Function.update_of_ne hy] at h; exact absurd h.symm (hw y)
  · subst hy; rw [Function.update_self, Function.update_of_ne hx] at h; exact absurd h (hw x)
  · rw [Function.update_of_ne hx, Function.update_of_ne hy] at h; exact hinj h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.isLatticeCell_starCell {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R τ : Finset (ℕ → ℚ)} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) (hτ : τ ⊆ R) {a : (ℕ → ℚ) → ℚ}
    (ha : ∀ x ∈ τ, 0 < a x ∧ a x < 1) {v : ℕ → ℚ} (hv : v ∈ τ) (hwL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∈ c.dualLattice) (hwP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a ∈ c.positiveOrthant) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v) = a v * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity c.support R := by
  obtain ⟨f, hinj, hf, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_enumeration_of_isLatticeCell hc
  have hvR : v ∈ R := hτ hv
  rw [← hf] at hvR
  obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hvR
  have hwR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_not_mem hc hτ (fun x hx => (ha x hx).2)
  have hfR : ∀ j, f j ∈ R := fun j => by rw [← hf]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  have hne : ∀ j, f j ≠ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a := fun j h => hwR (h ▸ hfR j)
  have hinj' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.update_injective hinj j0 hne
  have himg : Finset.univ.image (Function.update f j0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.starCell R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) v := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.image_update_eq_insert_erase hinj, hf, hj0]; rfl
  have hwsum : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a = ∑ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn τ a (f j) • f j := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_weightsOn_smul a hτ, ← hf, Finset.sum_image (fun x _ y _ h => hinj h)]
  have hdet : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support (Function.update f j0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a))).det = a v * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support f).det := by
    rw [hwsum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.det_columnMatrix_update_sum, hj0]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightsOn, hv]
  have hd' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.columnMatrix c.support (Function.update f j0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a))).det ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (ha v hv).1.ne' hd
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← himg, Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_coe]
  · intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · exact ⟨hwL, hwP⟩
    · exact hc.2.1 (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hx'))
  · rw [← himg]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_image_iff hinj').mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearIndependent_of_det_columnMatrix_ne_zero hd')
  · rw [← himg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_eq_abs_det hinj', hdet, ← hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.multiplicity_eq_abs_det hinj, abs_mul, abs_of_pos (ha v hv).1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
