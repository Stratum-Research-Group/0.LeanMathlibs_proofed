import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision.GoodSubdivisions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep.StarSubdivisionCompatibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.LatticePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCellMultiplicity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarCells
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarStepExistence
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_mul_lt (K δ : ℚ) (hδ : 0 < δ) : ∀ᶠ ε in nhdsWithin (0 : ℚ) (Set.Ioi 0), ε * K < δ := by
  have h : Filter.Tendsto (fun ε : ℚ => ε * K) (nhds 0) (nhds (0 * K)) :=
    Filter.tendsto_id.mul_const K
  rw [zero_mul] at h
  exact nhdsWithin_le_nhds (h (Iio_mem_nhds hδ))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_imp_of_imp_eventually {p : Prop} {q : ℚ → Prop} (h : p → ∀ᶠ ε in nhdsWithin (0 : ℚ) (Set.Ioi 0), q ε) :
    ∀ᶠ ε in nhdsWithin (0 : ℚ) (Set.Ioi 0), p → q ε := by
  by_cases hp : p
  · exact (h hp).mono (fun ε hε _ => hε)
  · exact Filter.Eventually.of_forall (fun ε h' => absurd h' hp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.value_gap_pos {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P)
    {τ : Finset (ℕ → ℚ)} {a : (ℕ → ℚ) → ℚ} (ha : ∀ x ∈ τ, 0 < a x)
    {p q : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp : p ∈ P) (hτp : ¬ τ ⊆ p.2) (hq : q ∈ P) (hτq : τ ⊆ q.2) :
    0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_weightedSum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.linearForm_weightedSum, ← Finset.sum_sub_distrib]
  have hnn : ∀ x ∈ τ, 0 ≤ a x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 x - a x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 x := fun x hx => by
    rw [← mul_sub]
    exact mul_nonneg (ha x hx).le (sub_nonneg.mpr (G.ray_compat p hp q hq x (hτq hx)).1)
  rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hτp
    intro x hx
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h.symm x hx
    rw [← mul_sub] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (ha x hx).ne'
    · exact (G.ray_compat p hp q hq x (hτq hx)).2 (sub_eq_zero.mp h1).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_isStarStep {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone} {g0 : (ℕ → ℚ) → ℚ} {P : Finset ((ℕ → ℚ) × Finset (ℕ → ℚ))} (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.GoodSubdivision c g0 P)
    {p0 : (ℕ → ℚ) × Finset (ℕ → ℚ)} (hp0 : p0 ∈ P) (hnb : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.GeneratesLatticePoints c p0.2) :
    ∃ (τ : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) (ε : ℚ) (m : (ℕ → ℚ) × Finset (ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ)),
      τ ⊆ p0.2 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.IsStarStep c g0 P τ a ε m := by
  obtain ⟨a, ha, ⟨r0, hr0, hpos⟩, hwL⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_lattice_point_in_box c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.mem_lattice_of_isCell (G.isCell p0 hp0)) hnb
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.sum_smul_eq_weightedSum_positiveSupport (fun r => (ha r).1)] at hwL
  set τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport p0.2 a
  have htau : τ.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨hr0, hpos⟩⟩
  have ha' : ∀ x ∈ τ, 0 < a x ∧ a x < 1 := fun x hx => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.pos_of_mem_positiveSupport hx, (ha x).2⟩
  have hwpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum_coord_pos (G.isCell p0 hp0) (G.boundary_unimodular p0 hp0) ha htau hwL
  have hex : ∀ (p : (ℕ → ℚ) × Finset (ℕ → ℚ)) (v : ℕ → ℚ), ∃ m : ℕ → ℚ,
      p ∈ P → ∀ s ∈ p.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support m s = if s = v then (a v)⁻¹ else 0 := by
    intro p v
    by_cases hp : p ∈ P
    · obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.exists_linearForm_interpolating (G.isCell p hp) (fun s => if s = v then (a v)⁻¹ else 0)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose m hm using hex
  have hC1 : ∀ᶠ ε in nhdsWithin (0 : ℚ) (Set.Ioi 0), ∀ p ∈ P, τ ⊆ p.2 → ∀ v ∈ τ, ∀ q ∈ P, ∀ r ∈ q.2,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r → ε * |_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support (m p v) r| < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 r - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 r := by
    refine (Filter.eventually_all_finset P).mpr (fun p _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_imp_of_imp_eventually (fun _ => ?_))
    refine (Filter.eventually_all_finset τ).mpr (fun v _ => ?_)
    refine (Filter.eventually_all_finset P).mpr (fun q _ => ?_)
    refine (Filter.eventually_all_finset q.2).mpr (fun r _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_imp_of_imp_eventually (fun hlt => ?_))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_mul_lt _ _ (sub_pos.mpr hlt)
  have hC2 : ∀ᶠ ε in nhdsWithin (0 : ℚ) (Set.Ioi 0), ∀ p ∈ P, ¬ τ ⊆ p.2 → ∀ q ∈ P, τ ⊆ q.2 →
      ε < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support p.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm c.support q.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.weightedSum τ a) := by
    refine (Filter.eventually_all_finset P).mpr (fun p hp => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_imp_of_imp_eventually (fun hτp => ?_))
    refine (Filter.eventually_all_finset P).mpr (fun q hq => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_imp_of_imp_eventually (fun hτq => ?_))
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.eventually_mul_lt 1 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.value_gap_pos G (fun x hx => (ha' x hx).1) hp hτp hq hτq)).mono
      (fun ε h => by rwa [mul_one] at h)
  obtain ⟨ε, h1, h2, h3⟩ := (hC1.and (hC2.and self_mem_nhdsWithin)).exists
  exact ⟨τ, a, ε, m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport_subset _ _, ⟨G, htau, ha', hwL, hwpos, ⟨p0, hp0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.positiveSupport_subset _ _⟩,
    fun p hp _ v _ s hs => hm p v hp s hs, h3, h1, h2⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.StarStepExistence
