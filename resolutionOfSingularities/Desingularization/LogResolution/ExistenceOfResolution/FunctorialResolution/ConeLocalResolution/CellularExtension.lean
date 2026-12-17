import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.FacetUnimodularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CellularExtension
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_split {A : Finset ℕ} {j : ℕ} (hj : j ∈ A) (H s : ℚ) (l t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm A H j l) t = s * H + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm A H j l) (t - s • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight A) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_unitWeight hj]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sub_min_smul_unitWeight_mem_positive {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} (hA : c.support.Nonempty) {t : ℕ → ℚ} (ht : t ∈ c.positiveOrthant) :
    0 ≤ c.support.inf' hA t ∧ t - (c.support.inf' hA t) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support ∈ c.positiveOrthant ∧
      ∃ j0 ∈ c.support, (t - (c.support.inf' hA t) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) j0 = 0 := by
  refine ⟨Finset.le_inf' hA t (fun i _ => ht.2 i), ⟨fun i hi => ?_, fun i => ?_⟩, ?_⟩
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hi, ht.1 i hi]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight]
    by_cases hi : i ∈ c.support
    · rw [if_pos hi]
      have : c.support.inf' hA t ≤ t i := Finset.inf'_le _ hi
      linarith
    · rw [if_neg hi, mul_zero, sub_zero]; exact ht.2 i
  · obtain ⟨j0, hj0, e⟩ := Finset.exists_mem_eq_inf' hA t
    exact ⟨j0, hj0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hj0, e]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.exists_cellular_extension_of_boundary {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} (hA : c.support.Nonempty) {bd : (ℕ → ℚ) → ℚ} {F : ℕ → Finset (ℕ → ℚ)}
    {R : ℕ → (ℕ → ℚ) → Finset (ℕ → ℚ)} (HF : ∀ j ∈ c.support, (F j).Nonempty)
    (H0 : ∀ b ∈ c.positiveOrthant, (∃ j ∈ c.support, b j = 0) → 0 ≤ bd b)
    (H1 : ∀ j ∈ c.support, ∀ l ∈ F j, ∀ b ∈ c.positiveOrthant, b j = 0 → bd b ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b)
    (H2 : ∀ j ∈ c.support, ∀ b ∈ c.positiveOrthant, b j = 0 → ∃ l ∈ F j, bd b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b)
    (H3 : ∀ j ∈ c.support, ∀ l ∈ F j, ∀ b ∈ c.positiveOrthant, b j = 0 → (bd b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l b ↔ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R j l)))
    (H4 : ∀ j ∈ c.support, ∀ l ∈ F j, (c.face (c.support.erase j)).IsUnimodularBasis (R j l)) :
    ∃ g : (ℕ → ℚ) → ℚ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCellularPiecewiseLinear c g ∧ ∀ t ∈ c.positiveOrthant, (∃ k ∈ c.support, t k = 0) → g t = bd t := by
  set H : ℚ := 2 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound c.support F + 1 with hHdef
  have hH : 2 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound c.support F + 1 ≤ H := le_refl _
  have hH0 : 0 ≤ H := by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.coefficientBound_nonneg c.support F; linarith
  set Fs := c.support.biUnion (fun j => (F j).image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j)) with hFs
  have hmemFs : ∀ L, L ∈ Fs ↔ ∃ j ∈ c.support, ∃ l ∈ F j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l = L := by
    intro L; simp [Fs, Finset.mem_biUnion, Finset.mem_image]
  have hne : Fs.Nonempty := by
    obtain ⟨j, hj⟩ := hA
    obtain ⟨l, hl⟩ := HF j hj
    exact ⟨_, (hmemFs _).mpr ⟨j, hj, l, hl, rfl⟩⟩
  have gval : ∀ t ∈ c.positiveOrthant, Fs.inf' hne (fun L => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support L t) =
      c.support.inf' hA t * H + bd (t - c.support.inf' hA t • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) := by
    intro t ht
    obtain ⟨_, hbP, j0, hj0, hb0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sub_min_smul_unitWeight_mem_positive hA ht
    apply le_antisymm
    · obtain ⟨l0, hl0, e0⟩ := H2 j0 hj0 _ hbP hb0
      have hL0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j0 l0 ∈ Fs := (hmemFs _).mpr ⟨j0, hj0, l0, hl0, rfl⟩
      refine le_trans (Finset.inf'_le _ hL0) (le_of_eq ?_)
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j0 l0) t = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_split hj0 H (c.support.inf' hA t)]
      congr 1
      exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_le_tent_and_eq_iff H1 H2 hH hj0 hl0 hbP hj0 hb0).2.mpr ⟨hb0, e0⟩).symm
    · refine Finset.le_inf' hne _ (fun L hL => ?_)
      obtain ⟨j, hj, l, hl, rfl⟩ := (hmemFs L).mp hL
      show _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l) t
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_split hj H (c.support.inf' hA t)]
      have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_le_tent_and_eq_iff H1 H2 hH hj hl hbP hj0 hb0).1
      linarith
  refine ⟨fun t => Fs.inf' hne (fun L => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support L t),
    ⟨fun t ht => ?_, Fs, hne, fun t _ => rfl, fun L hL => ?_⟩, fun t ht hk => ?_⟩
  · obtain ⟨hs0, hbP, j0, hj0, hb0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sub_min_smul_unitWeight_mem_positive hA ht
    show 0 ≤ Fs.inf' hne (fun L => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support L t)
    rw [gval t ht]
    have := H0 _ hbP ⟨j0, hj0, hb0⟩
    have := mul_nonneg hs0 hH0
    linarith
  · obtain ⟨j, hj, l, hl, rfl⟩ := (hmemFs L).mp hL
    have hU := H4 j hj l hl
    have hwR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_not_mem_facet_cell hj hU
    refine ⟨insert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) (R j l), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.insert_unitWeight_isLatticeCell hj hU).1, ?_, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.insert_unitWeight_isLatticeCell hj hU).2⟩
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, e⟩
      obtain ⟨hs0, hbP, j0, hj0, hb0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.sub_min_smul_unitWeight_mem_positive hA ht
      have e' : bd (t - c.support.inf' hA t • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l) (t - c.support.inf' hA t • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) := by
        have e1 : Fs.inf' hne (fun L => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support L t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tentForm c.support H j l) t := e
        rw [gval t ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_split hj H (c.support.inf' hA t)] at e1
        linarith
      obtain ⟨hbj, e2⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_le_tent_and_eq_iff H1 H2 hH hj hl hbP hj0 hb0).2.mp e'
      obtain ⟨a, ha, hab⟩ := (H3 j hj l hl _ hbP hbj).mp e2
      refine ⟨fun r => if r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support then c.support.inf' hA t else a r, fun r hr => ?_, ?_⟩
      · by_cases h : r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support
        · simp only [if_pos h]; exact hs0
        · simp only [if_neg h]; exact ha r ((Finset.mem_insert.mp hr).resolve_left h)
      · rw [Finset.sum_insert hwR]
        beta_reduce
        rw [if_pos rfl]
        have : ∑ r ∈ R j l, (if r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support then c.support.inf' hA t else a r) • r = ∑ r ∈ R j l, a r • r :=
          Finset.sum_congr rfl (fun r hr => by rw [if_neg (fun h => hwR (by rw [← h]; exact hr))])
        rw [this, ← hab]
        abel
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.sum_insert hwR]
      have hb'span : ∑ r ∈ R j l, a r • r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R j l) :=
        ⟨a, fun r hr => ha r (Finset.mem_insert_of_mem hr), rfl⟩
      have hb'supp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.eq_zero_of_mem_positive_span_of_support (fun r hr => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular hj hU hr).2.2) hb'span
      have hb'nn := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.nonneg_of_mem_positive_span (fun r hr => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_of_facet_unimodular hj hU hr).2.1.2) hb'span
      have haw : 0 ≤ a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) := ha _ (Finset.mem_insert_self _ _)
      have hb'j : (∑ r ∈ R j l, a r • r) j = 0 := hb'supp j (Finset.notMem_erase j c.support)
      have hb'P : ∑ r ∈ R j l, a r • r ∈ c.positiveOrthant :=
        ⟨fun i hi => hb'supp i (fun h => hi (Finset.mem_of_mem_erase h)), hb'nn⟩
      have hwv : ∀ i, (a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support + ∑ r ∈ R j l, a r • r) i =
          a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support i + (∑ r ∈ R j l, a r • r) i := fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have htP : a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support + ∑ r ∈ R j l, a r • r ∈ c.positiveOrthant := by
        refine ⟨fun i hi => ?_, fun i => ?_⟩
        · rw [hwv, hb'P.1 i hi]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hi]
        · rw [hwv]; have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight_mem_positive c).2 i; have := hb'nn i; positivity
      have hs : c.support.inf' hA (a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support + ∑ r ∈ R j l, a r • r) = a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) := by
        apply le_antisymm
        · have h1 := Finset.inf'_le (a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support + ∑ r ∈ R j l, a r • r) hj
          have h2 : (a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support + ∑ r ∈ R j l, a r • r) j = a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight c.support) := by
            rw [hwv, hb'j]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, hj]
          exact le_trans h1 (le_of_eq h2)
        · exact Finset.le_inf' hA _ (fun i hi => by rw [hwv]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.unitWeight, if_pos hi]; linarith [hb'nn i])
      refine ⟨htP, ?_⟩
      show Fs.inf' hne _ = _
      rw [gval _ htP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.linearForm_tentForm_split hj H (c.support.inf' hA _), hs, add_sub_cancel_left]
      congr 1
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.boundary_le_tent_and_eq_iff H1 H2 hH hj hl hb'P hj hb'j).2.mpr ⟨hb'j, (H3 j hj l hl _ hb'P hb'j).mpr hb'span⟩
  · obtain ⟨k, hk, hk0⟩ := hk
    have hs : c.support.inf' hA t = 0 := le_antisymm
      (by have : c.support.inf' hA t ≤ t k := Finset.inf'_le _ hk; linarith)
      (Finset.le_inf' hA t (fun i _ => ht.2 i))
    show Fs.inf' hne _ = bd t
    rw [gval t ht, hs]
    simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CellularExtension
