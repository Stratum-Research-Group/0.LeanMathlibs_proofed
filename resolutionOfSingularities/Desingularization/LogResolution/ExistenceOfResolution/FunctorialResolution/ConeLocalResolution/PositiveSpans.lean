import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CompatibleResolution
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_add (A : Finset ℕ) (l t u : ℕ → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (t + u) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l u := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_sub (A : Finset ℕ) (l t u : ℕ → ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (t - u) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l u := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_smul (A : Finset ℕ) (l t : ℕ → ℚ) (a : ℚ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l (a • t) = a * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_of_support_subset {A B : Finset ℕ} (hB : B ⊆ A) (l t : ℕ → ℚ) (ht : ∀ j ∉ B, t j = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm B l t := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  symm
  exact Finset.sum_subset hB (fun j _ hj => by rw [ht j hj, mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_face_positive_iff (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {B : Finset ℕ} (hB : B ⊆ c.support) (t : ℕ → ℚ) :
    t ∈ (c.face B).positiveOrthant ↔ t ∈ c.positiveOrthant ∧ ∀ j ∉ B, t j = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun j hj => h1 j (fun h => hj (hB h)), h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩
    exact ⟨h1, h2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_restrict_int (B : Finset ℕ) (l : ℕ → ℤ) (t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm B (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B l j : ℤ) : ℚ)) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm B (fun j => (l j : ℚ)) t := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  exact Finset.sum_congr rfl (fun j hj => by simp only []; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.restrictInt_apply, if_pos hj])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_face_lattice_iff (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {B : Finset ℕ} (hB : B ⊆ c.support) {t : ℕ → ℚ} (ht : ∀ j ∉ B, t j = 0) :
    t ∈ (c.face B).dualLattice ↔ t ∈ c.dualLattice := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨fun j hj => ht j (fun h => hj (hB h)), fun l hl => ?_⟩
    obtain ⟨z, hz⟩ := h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B l) (AddSubgroup.mem_map_of_mem _ hl)
    have hz' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm B (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B l j : ℤ) : ℚ)) t = z := hz
    exact ⟨z, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_of_support_subset hB _ t ht, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_restrict_int B l t]; exact hz'⟩
  · rintro ⟨_, h⟩
    refine ⟨ht, fun l' hl' => ?_⟩
    obtain ⟨l, hl, rfl⟩ := AddSubgroup.mem_map.mp hl'
    obtain ⟨z, hz⟩ := h l hl
    refine ⟨z, ?_⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm B (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict B l j : ℤ) : ℚ)) t = z
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_restrict_int B l t, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_of_support_subset hB _ t ht]
    exact hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.eq_zero_of_mem_positive_span_of_support {R : Finset (ℕ → ℚ)} {B : Finset ℕ} (hR : ∀ r ∈ R, ∀ j ∉ B, r j = 0) {t : ℕ → ℚ}
    (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R) : ∀ j ∉ B, t j = 0 := by
  obtain ⟨a, _, rfl⟩ := ht
  intro j hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero (fun r hr => by rw [hR r hr j hj, mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.nonneg_of_mem_positive_span {R : Finset (ℕ → ℚ)} (hR : ∀ r ∈ R, ∀ j, 0 ≤ r j) {t : ℕ → ℚ}
    (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R) : ∀ j, 0 ≤ t j := by
  obtain ⟨a, ha, rfl⟩ := ht
  intro j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg (fun r hr => mul_nonneg (ha r hr) (hR r hr j))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coeff_eq_of_linearIndependent {R : Finset (ℕ → ℚ)} (hli : LinearIndependent ℚ (fun r : R => (r : ℕ → ℚ)))
    {a b : (ℕ → ℚ) → ℚ} (h : ∑ r ∈ R, a r • r = ∑ r ∈ R, b r • r) : ∀ r ∈ R, a r = b r := by
  rw [Fintype.linearIndependent_iff] at hli
  have h0 := hli (fun r => a r.1 - b r.1) (by
    show ∑ i : R, (a i.1 - b i.1) • i.1 = 0
    rw [Finset.sum_coe_sort R (fun r => (a r - b r) • r)]
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  intro r hr
  exact sub_eq_zero.mp (h0 ⟨r, hr⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.generatesLatticePoints_subset {d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R R' : Finset (ℕ → ℚ)} (hli : LinearIndependent ℚ (fun r : R => (r : ℕ → ℚ)))
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints d R) (hsub : R' ⊆ R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints d R' := by
  classical
  rintro t ht ⟨a, ha, hta⟩
  let a' : (ℕ → ℚ) → ℚ := fun r => if r ∈ R' then a r else 0
  have hsum : ∑ r ∈ R, a' r • r = ∑ r ∈ R', a r • r := by
    rw [← Finset.sum_subset hsub (f := fun r => a' r • r) (fun r _ hr => by simp [a', hr])]
    exact Finset.sum_congr rfl (fun r hr => by simp [a', hr])
  obtain ⟨n, hn⟩ := hN t ht ⟨a', fun r _ => by by_cases h : r ∈ R' <;> simp [a', h, ha r], by rw [hsum]; exact hta⟩
  have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coeff_eq_of_linearIndependent hli (a := fun r => (n r : ℚ)) (b := a') (by rw [← hn, hsum]; exact hta)
  refine ⟨n, ?_⟩
  rw [hn]
  refine (Finset.sum_subset hsub (fun r hr hr' => ?_)).symm
  have := hc r hr
  simp only [a', hr', if_false] at this
  rw [this, zero_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.generatesLatticePoints_of_face (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) {B : Finset ℕ} (hB : B ⊆ c.support) {R : Finset (ℕ → ℚ)}
    (hR : ∀ r ∈ R, ∀ j ∉ B, r j = 0) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints (c.face B) R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R :=
  fun t ht hs => h t ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_face_lattice_iff c hB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.eq_zero_of_mem_positive_span_of_support hR hs)).mpr ht) hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
