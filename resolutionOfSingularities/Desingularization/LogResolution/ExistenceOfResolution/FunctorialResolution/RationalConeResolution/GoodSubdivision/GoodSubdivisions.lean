import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.Multiplicity
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
section

open scoped Classical

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (g0 : (ℕ → ℚ) → ℚ) (P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))) : Prop where
  nonempty : P.Nonempty
  isCell : ∀ p ∈ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c p.2
  boundary_unimodular : ∀ p ∈ P, ∀ R' ⊆ p.2, (∃ j ∈ c.support, ∀ r ∈ R', r j = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c R'
  linearForm_nonneg : ∀ p ∈ P, ∀ r ∈ p.2, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r
  covers : ∀ t ∈ c.positiveOrthant, ∃ p ∈ P, t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan p.2
  ray_compat : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ q.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r → r ∈ p.2)
  boundary_value : ∀ t ∈ c.positiveOrthant, (∃ j ∈ c.support, t j = 0) → P.inf' nonempty (fun p => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 t) = g0 t

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq {A : Finset ℕ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} (hne : P.Nonempty)
    (hray : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ q.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A q.1 r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A p.1 r)
    {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan p.2) :
    P.inf' hne (fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A q.1 t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A p.1 t := by
  apply le_antisymm (Finset.inf'_le _ hp)
  exact Finset.le_inf' _ _ (fun q hq => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_le_of_mem_positiveSpan (fun r hr => hray q hq p hp r hr) ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) : ∀ r ∈ R, r ∈ c.positiveOrthant :=
  fun r hr => (h.2.1 (Finset.mem_coe.mpr hr)).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_lattice_of_isCell {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {R : Finset (ℕ → ℚ)} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsLatticeCell c R) : ∀ r ∈ R, r ∈ c.dualLattice :=
  fun r hr => (h.2.1 (Finset.mem_coe.mpr hr)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_of_linearForm_eq {A : Finset ℕ} {l l' : ℕ → ℚ} {Q R : Finset (ℕ → ℚ)}
    (hle : ∀ r ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l r ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l' r) (heq : ∀ r ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l r = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l' r → r ∈ R)
    {t : ℕ → ℚ} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q) (hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l' t) : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R := by
  obtain ⟨a, ha, rfl⟩ := ht
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_sum_smul] at hlt
  have h0 : ∑ r ∈ Q, a r * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l' r - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A l r) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hlt, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun r hr => mul_nonneg (ha r hr) (sub_nonneg.mpr (hle r hr)))).mp h0
  have hin : ∀ r ∈ Q, a r ≠ 0 → r ∈ R := by
    intro r hr har
    rcases mul_eq_zero.mp (hz r hr) with h | h
    · exact absurd h har
    · exact heq r hr (sub_eq_zero.mp h).symm
  refine ⟨fun r => if r ∈ Q then a r else 0, fun r _ => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact ha r h
    · exact le_refl 0
  have e1 : ∑ r ∈ Q, a r • r = ∑ r ∈ Q ∩ R, a r • r := by
    refine (Finset.sum_subset Finset.inter_subset_left (fun r hr hr' => ?_)).symm
    have : a r = 0 := by
      by_contra h
      exact hr' (Finset.mem_inter.mpr ⟨hr, hin r hr h⟩)
    rw [this, zero_smul]
  have e2 : ∑ r ∈ R, (if r ∈ Q then a r else 0) • r = ∑ r ∈ Q ∩ R, a r • r := by
    rw [← Finset.sum_subset Finset.inter_subset_right (f := fun r => (if r ∈ Q then a r else 0) • r)
      (fun r hrR hr' => by
        have : r ∉ Q := fun h => hr' (Finset.mem_inter.mpr ⟨h, hrR⟩)
        simp [this])]
    exact Finset.sum_congr rfl (fun r hr => by rw [if_pos (Finset.mem_inter.mp hr).1])
  rw [e1, e2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.domain_of_linearity_eq_positiveSpan {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P)
    {p : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) :
    {t | t ∈ c.positiveOrthant ∧ P.inf' G.nonempty (fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan p.2 := by
  have hray := fun p hp q hq r hr => (G.ray_compat p hp q hq r hr).1
  ext t
  constructor
  · rintro ⟨ht, heq⟩
    obtain ⟨q, hq, htq⟩ := G.covers t ht
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq G.nonempty hray hq htq] at heq
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveSpan_of_linearForm_eq (fun r hr => (G.ray_compat p hp q hq r hr).1)
      (fun r hr => (G.ray_compat p hp q hq r hr).2) htq heq
  · intro ht
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSpan_subset_positiveCone c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_positiveCone_of_isCell (G.isCell p hp)) ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq G.nonempty hray hp ht⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_resolution_of_goodSubdivision {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P)
    (hnb : ∀ p ∈ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c p.2) :
    ∃ g', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear c g' ∧ ∀ t ∈ c.positiveOrthant, (∃ j ∈ c.support, t j = 0) → g' t = g0 t := by
  have hray := fun p hp q hq r hr => (G.ray_compat p hp q hq r hr).1
  have hF : (P.image Prod.fst).Nonempty := G.nonempty.image _
  have hg : ∀ t, (P.image Prod.fst).inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t)
      = P.inf' G.nonempty (fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 t) := by
    intro t
    rw [Finset.inf'_image]
    rfl
  refine ⟨fun t => (P.image Prod.fst).inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t), ⟨fun t ht => ?_, P.image Prod.fst, hF,
    fun t _ => rfl, fun l hl => ?_⟩, fun t ht hb => ?_⟩
  · obtain ⟨q, hq, htq⟩ := G.covers t ht
    show 0 ≤ (P.image Prod.fst).inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t)
    rw [hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.inf'_linearForm_eq G.nonempty hray hq htq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_nonneg_of_mem_positiveSpan (G.linearForm_nonneg q hq) htq
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    have hc := G.isCell p hp
    refine ⟨p.2, ⟨hc.1, hc.2.1, hc.2.2, hnb p hp⟩, ?_⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.domain_of_linearity_eq_positiveSpan G hp]
    ext t
    simp only [Set.mem_setOf_eq, hg]
  · show (P.image Prod.fst).inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support l t) = g0 t
    rw [hg]
    exact G.boundary_value t ht hb

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
