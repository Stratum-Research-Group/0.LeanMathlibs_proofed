import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.OrbitChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

noncomputable def monomialChartAway (hb : ChartAxioms Λ) (hg : GradingProperties Λ) {n : ℕ} {F : EquivariantBoundaryVariety Λ K n} {p : ℕ} {V : PointSpace Λ K}
    {R x y : Subalgebra Λ K} (D : OrbitChart F p V R x y) {h : K} (hhA : h ∈ D.A) (hh : IsHomogeneous F.G h) (hhx : IsUnitIn x h) :
    OrbitChart F p V R x y :=
  have hhy : IsUnitIn y h := by obtain ⟨l, hl⟩ := hh; exact (D.iso l h hhA hl).2 hhx
  have h0 : h ≠ 0 := hhx.2.1
  have hle : D.A ≤ away D.A h := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away D.A h
  have hxA' : x ∈ spec (away D.A h) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hhA h0 D.xA hhx
  have hyA' : y ∈ spec (away D.A h) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hhA h0 D.yA hhy
  { A := away D.A h
    chart := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away D.chart hhA h0).1
    inv := by
      obtain ⟨dh, hdh⟩ := hh
      have hHi : IsHomogeneous F.G h⁻¹ := ⟨-dh, F.G.inv _ _ hdh⟩
      have := hg.adjoin (G := F.G) (S := {h⁻¹}) D.inv
        (by intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hHi)
      have h' : F.G.IsHomogeneous (away D.A h) := by simpa [away] using this
      exact h'
    sub := fun R' hR' => D.sub (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hhA h0 hR').1
    xA := hxA'
    yA := hyA'
    iso := isUnitIn_iff_of_away D.iso hhA hh hhx hhy (hb.spec_iff.1 hxA').2.1 (hb.spec_iff.1 hyA').2.1
    nr := D.nr
    xp := D.xp
    dx := D.dx
    xpA := fun i => hle (D.xpA i)
    xpd := D.xpd
    xpy := D.xpy
    α := D.α
    hα := D.hα
    g1 := D.g1
    g1A := hle D.g1A
    hpg := D.hpg
    hpi := fun R' hR' => D.hpi R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hhA h0 hR').1
    hmax := D.hmax
    hdim := D.hdim
    xsR := D.xsR }

theorem exists_orbitChart_subalgebra_eq_away (hb : ChartAxioms Λ) (hg : GradingProperties Λ) {n : ℕ} {F : EquivariantBoundaryVariety Λ K n} {p : ℕ} {V : PointSpace Λ K}
    {R x y : Subalgebra Λ K} (D : OrbitChart F p V R x y) {h : K} (hhA : h ∈ D.A) (hh : IsHomogeneous F.G h) (hhx : IsUnitIn x h) :
    ∃ D' : OrbitChart F p V R x y, D'.A = away D.A h ∧ Set.range D'.xp = Set.range D.xp :=
  ⟨monomialChartAway hb hg D hhA hh hhx, rfl, rfl⟩

structure ShrunkMonomialChart {n : ℕ} (F : EquivariantBoundaryVariety Λ K n) (p : ℕ) (V : PointSpace Λ K) (R x y : Subalgebra Λ K) (T : Finset K)
    extends OrbitChart F p V R x y where
  units : HasUnitOfEachUnitWeight F.G A x
  nak : HomogeneousNonUnitsMemSpan F.G A x xp
  memT : ∀ f ∈ T, f ∈ A

theorem nonempty_shrunkMonomialChart (hb : ChartAxioms Λ) (hg : GradingProperties Λ) {n : ℕ} {F : EquivariantBoundaryVariety Λ K n} {p : ℕ} {V : PointSpace Λ K}
    {R x y : Subalgebra Λ K} (D : OrbitChart F p V R x y) (T : Finset K) (hT : ∀ f ∈ T, f ∈ x ∧ IsHomogeneous F.G f) :
    Nonempty (ShrunkMonomialChart F p V R x y T) := by
  classical
  obtain ⟨P1, hP1A, hP1h, hP1x, hU1⟩ := exists_isHomogeneous_away_hasUnitOfEachUnitWeight hb hg F.G D.chart D.inv D.xA
  obtain ⟨D2, hD2A, -⟩ := exists_orbitChart_subalgebra_eq_away hb hg D hP1A hP1h hP1x
  have hU2 : HasUnitOfEachUnitWeight F.G D2.A x := by rw [hD2A]; exact hU1
  obtain ⟨H2, hH2A, hH2h, hH2x, hTH⟩ := exists_isHomogeneous_unit_subset_away hg F.G D2.inv D2.xA T hT
  obtain ⟨D3, hD3A, -⟩ := exists_orbitChart_subalgebra_eq_away hb hg D2 hH2A hH2h hH2x
  have hU3 : HasUnitOfEachUnitWeight F.G D3.A x := by rw [hD3A]; exact hasUnitOfEachUnitWeight_away hU2 hH2A hH2h hH2x
  have hT3 : ∀ f ∈ T, f ∈ D3.A := by rw [hD3A]; exact hTH
  obtain ⟨s3, hs3A, hs3h, hs3x, hs3N⟩ := exists_isHomogeneous_unit_mul_mem_spanIn hb hg F.G D3.chart D3.inv D3.yA D3.iso D3.xp
    (fun i => ⟨D3.dx i, D3.xpd i⟩) D3.hmax
  obtain ⟨D4, hD4A, hD4xp⟩ := exists_orbitChart_subalgebra_eq_away hb hg D3 hs3A hs3h hs3x
  have hU4 : HasUnitOfEachUnitWeight F.G D4.A x := by rw [hD4A]; exact hasUnitOfEachUnitWeight_away hU3 hs3A hs3h hs3x
  have hT4 : ∀ f ∈ T, f ∈ D4.A := fun f hf => by rw [hD4A]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away D3.A s3 (hT3 f hf)
  have hx4 : D4.A ≤ x := (hb.spec_iff.1 D4.xA).2.1
  have hN4 : HomogeneousNonUnitsMemSpan F.G D4.A x D4.xp := by
    unfold HomogeneousNonUnitsMemSpan
    rw [hD4xp]
    intro l a ha hal hax
    rw [hD4A] at ha hx4 ⊢
    have hs0 : s3 ≠ 0 := hs3x.2.1
    obtain ⟨k, hk⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hs3A hs0).1 ha
    obtain ⟨ws, hws⟩ := hs3h
    have hnk : ¬ IsUnitIn x (s3 ^ k * a) := by
      intro hu
      have hu' : IsUnitIn x (a * s3 ^ k) := by rwa [mul_comm] at hu
      exact hax (isUnitIn_left_of_mul hu' (hx4 ha) (hx4 ((away D3.A s3).pow_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away D3.A s3 hs3A) k)))
    have h1 := hs3N _ _ hk (F.G.mul _ _ _ _ (pow_mem_piece F.G hws k) hal) hnk
    have h2 : s3 ^ (k + 1) * a ∈ spanIn D3.A (Set.range D3.xp) := by
      rw [pow_succ, mul_comm (s3 ^ k), mul_assoc]; exact h1
    exact mem_spanIn_away_of_pow_mul_mem hs3A hs0 h2
  exact ⟨{ toOrbitChart := D4, units := hU4, nak := hN4, memT := hT4 }⟩
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
