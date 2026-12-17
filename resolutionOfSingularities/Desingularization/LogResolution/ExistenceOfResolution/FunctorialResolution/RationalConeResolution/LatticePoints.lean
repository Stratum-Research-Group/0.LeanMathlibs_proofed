import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul (A : Finset ℕ) (l : ℕ → ℚ) (R : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (∑ r ∈ R, a r • r) = ∑ r ∈ R, a r * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l r := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]
  | insert x R hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_smul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_add_smul (A : Finset ℕ) (l m t : ℕ → ℚ) (e : ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (l + e • m) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t + e * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A m t := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_self {R : Finset (ℕ → ℚ)} {r : ℕ → ℚ} (hr : r ∈ R) : r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R := by
  classical
  refine ⟨fun x => if x = r then 1 else 0, fun x _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (fun h => absurd hr h)]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_mono {R R' : Finset (ℕ → ℚ)} (h : R ⊆ R') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R' := by
  classical
  rintro t ⟨a, ha, rfl⟩
  refine ⟨fun x => if x ∈ R then a x else 0, fun x _ => by dsimp only; split_ifs with hx; exact ha x hx; exact le_refl 0, ?_⟩
  rw [← Finset.sum_subset h (fun x _ hx => by simp [hx])]
  exact Finset.sum_congr rfl (fun x hx => by simp [hx])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_subset_positiveCone (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {R : Finset (ℕ → ℚ)} (hR : ∀ r ∈ R, r ∈ c.positiveOrthant) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R ⊆ c.positiveOrthant :=
  fun _ ht => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.eq_zero_of_mem_positive_span_of_support (fun r hr => (hR r hr).1) ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.nonneg_of_mem_positive_span (fun r hr => (hR r hr).2) ht⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_nonneg_of_mem_positiveSpan {A : Finset ℕ} {l : ℕ → ℚ} {R : Finset (ℕ → ℚ)} (hR : ∀ r ∈ R, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l r)
    {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t := by
  obtain ⟨a, ha, rfl⟩ := ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul]
  exact Finset.sum_nonneg (fun r hr => mul_nonneg (ha r hr) (hR r hr))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_le_of_mem_positiveSpan {A : Finset ℕ} {l l' : ℕ → ℚ} {R : Finset (ℕ → ℚ)} (hR : ∀ r ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l' r)
    {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l' t := by
  obtain ⟨a, ha, rfl⟩ := ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul]
  exact Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hR r hr) (ha r hr))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zero_mem_lattice (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : (0 : ℕ → ℚ) ∈ c.dualLattice :=
  ⟨fun _ _ => rfl, fun l _ => ⟨0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.add_mem_lattice {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {t u : ℕ → ℚ} (ht : t ∈ c.dualLattice) (hu : u ∈ c.dualLattice) : t + u ∈ c.dualLattice := by
  refine ⟨fun j hj => by simp [ht.1 j hj, hu.1 j hj], fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht.2 l hl
  obtain ⟨z', hz'⟩ := hu.2 l hl
  exact ⟨z + z', by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_add, hz, hz']; push_cast; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zsmul_mem_lattice {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {t : ℕ → ℚ} (ht : t ∈ c.dualLattice) (z : ℤ) : (z : ℚ) • t ∈ c.dualLattice := by
  refine ⟨fun j hj => by simp [ht.1 j hj], fun l hl => ?_⟩
  obtain ⟨z', hz'⟩ := ht.2 l hl
  exact ⟨z * z', by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_smul, hz']; push_cast; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.neg_mem_lattice {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {t : ℕ → ℚ} (ht : t ∈ c.dualLattice) : -t ∈ c.dualLattice := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zsmul_mem_lattice ht (-1)
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sub_mem_lattice {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {t u : ℕ → ℚ} (ht : t ∈ c.dualLattice) (hu : u ∈ c.dualLattice) : t - u ∈ c.dualLattice := by
  rw [sub_eq_add_neg]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.add_mem_lattice ht (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.neg_mem_lattice hu)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_zsmul_mem_lattice {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (hR : ∀ r ∈ R, r ∈ c.dualLattice) (z : (ℕ → ℚ) → ℤ) :
    (∑ r ∈ R, (z r : ℚ) • r) ∈ c.dualLattice := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zero_mem_lattice c
  | insert x R hx ih =>
    rw [Finset.sum_insert hx]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.add_mem_lattice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.zsmul_mem_lattice (hR x (Finset.mem_insert_self x R)) _)
      (ih (fun r hr => hR r (Finset.mem_insert_of_mem hr)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_common_denominator (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (hc : c.IsAdmissible) :
    ∃ D : ℕ, 0 < D ∧ ∀ t ∈ c.dualLattice, ∀ j, ∃ z : ℤ, (D : ℚ) * t j = z := by
  classical
  have h1 : ∀ j ∈ c.support, ∃ n : ℕ, 0 < n ∧ ∀ t ∈ c.dualLattice, ∃ z : ℤ, (n : ℚ) * t j = z := by
    intro j hj
    obtain ⟨n, hn, hmem⟩ := hc.2 (Pi.single j 1) (fun i hi => by
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [Pi.single_apply, this])
    refine ⟨n, hn, fun t ht => ?_⟩
    obtain ⟨z, hz⟩ := ht.2 _ hmem
    refine ⟨z, ?_⟩
    rw [← hz]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (fun h => absurd hj h)]
    simp
  choose! n hn hz using h1
  refine ⟨∏ j ∈ c.support, n j, Finset.prod_pos hn, fun t ht j => ?_⟩
  by_cases hj : j ∈ c.support
  · obtain ⟨z, hz⟩ := hz j hj t ht
    refine ⟨(∏ i ∈ c.support.erase j, n i : ℕ) * z, ?_⟩
    rw [← Finset.mul_prod_erase c.support n hj]
    push_cast
    rw [← hz]
    ring
  · exact ⟨0, by rw [ht.1 j hj]; simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_lattice_point_in_box (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {R : Finset (ℕ → ℚ)} (hR : ∀ r ∈ R, r ∈ c.dualLattice) (h : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R) :
    ∃ a : (ℕ → ℚ) → ℚ, (∀ r, 0 ≤ a r ∧ a r < 1) ∧ (∃ r ∈ R, 0 < a r) ∧ (∑ r ∈ R, a r • r) ∈ c.dualLattice := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints at h
  push Not at h
  obtain ⟨t, ht, ⟨c0, hc0, rfl⟩, hno⟩ := h
  refine ⟨fun r => Int.fract (c0 r), fun r => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hno (fun r => (⌊c0 r⌋).toNat)
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have h0 : Int.fract (c0 r) = 0 := le_antisymm (hall r hr) (Int.fract_nonneg _)
    have hfl : (0 : ℤ) ≤ ⌊c0 r⌋ := Int.floor_nonneg.mpr (hc0 r hr)
    congr 1
    rw [Int.fract, sub_eq_zero] at h0
    have e : ((⌊c0 r⌋.toNat : ℕ) : ℚ) = ((⌊c0 r⌋ : ℤ) : ℚ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl]
    rw [e]; exact h0
  · have : (∑ r ∈ R, Int.fract (c0 r) • r) = (∑ r ∈ R, c0 r • r) - ∑ r ∈ R, ((⌊c0 r⌋ : ℤ) : ℚ) • r := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun r _ => by rw [Int.fract, sub_smul])
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sub_mem_lattice ht (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_zsmul_mem_lattice hR _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
