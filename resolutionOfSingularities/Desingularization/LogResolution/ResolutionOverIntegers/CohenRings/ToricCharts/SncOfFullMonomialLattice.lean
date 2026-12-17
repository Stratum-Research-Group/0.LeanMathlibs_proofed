import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupGoodness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsToricChartAtPoint ExistsFacePrime IsLogRegularOfLogBlowupPoint)
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart hiding isUnitIn_div isUnitIn_inv isUnitIn_mono isUnitIn_mul isUnitIn_one isUnitIn_pow isUnitIn_zpow ord_eq_of_isUnitIn_div_zpow
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates
variable {k : Type u} [CommRing k] {mt : ℕ} {t : Fin mt → k}

theorem isSncAt_of_monomialLattice_eq_top (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : ExistsToricChartAtPoint k t)
    (hKr : KrullDomainProperty k)
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K}
    (hGS : IsGoodLogSetting X π₀ V) (htX : (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)) {R : Subalgebra k K} (hR : R ∈ V) (hLat : monomialLattice V (pullback X π₀) R = ⊤) :
    IsSncAt (pullback X π₀) R := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, hpX, hPS⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, hL⟩ := exists_away_isToricChart hGC hGS htX hA hRA hAV ⟨S, hSf, hSA, hS⟩ hR C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hPtR : IsChartPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQM : ∀ b ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ boundaryMonoid (pullback X π₀) R := fun b hb =>
    (monomial_mem_boundaryMonoid hπR C hb).1
  have hQR : ∀ b ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b ∈ R := fun b hb => (hQM b hb).1
  have hfin : (components V (pullback X π₀) R).Finite :=
    (localToricStructure_strata_finite k hB hV hI hGC K X π₀ V hGS htX).subset (fun ξ hξ => ⟨hξ.1, hξ.2.2.1⟩)
  have hinj0 : ∀ d, IsUnitIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e d) → d = 0 := fun d hd => eq_zero_of_isUnitIn_monomial C d hd
  have hcomp : ∀ ξ ∈ components V (pullback X π₀) R, ∃ g ∈ boundaryMonoid (pullback X π₀) ξ, ¬ IsUnitIn ξ g ∧
      (∀ m ∈ boundaryMonoid (pullback X π₀) ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a / g ^ (ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a))) := by
    intro ξ hξ
    exact exists_generator_isUnitIn_monomial_div_pow_ord hξ.2.2 C.gen (fun b hb => mem_boundaryMonoid_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2.1 (hQM b hb))
  have hadd : ∀ ξ ∈ components V (pullback X π₀) R, ∀ a b, ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (a + b)) =
      ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) + ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) := by
    intro ξ hξ a b
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ hξ
    apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.ord_eq_of_isUnitIn_div_zpow hg hgU hall
    have e1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (a + b) / g ^ (ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) + ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)) =
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a / g ^ (ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a))) *
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b / g ^ (ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b))) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add, zpow_add₀ hg.2.1]; field_simp
    rw [e1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul (hexp a) (hexp b)
  have hmemξ : ∀ ξ ∈ components V (pullback X π₀) R, ∀ a, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ∈ ξ ↔ 0 ≤ ord (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) := by
    intro ξ hξ a
    obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ hξ
    exact mem_iff_nonneg_of_isUnitIn_div_zpow hg.1 hg.2.1 hgU (hexp a)
  let lam : (Fin C.r → ℤ) →+ (components V (pullback X π₀) R → ℤ) :=
    { toFun := fun a ξ => ord (pullback X π₀) ξ.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)
      map_zero' := by
        funext ξ; rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_zero]; exact ord_eq_zero_of_isUnitIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one _)
      map_add' := by intro a b; funext ξ; exact hadd ξ.1 ξ.2 a b }
  have hlam : ∀ a (ξ : components V (pullback X π₀) R), lam a ξ = ord (pullback X π₀) ξ.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) := fun _ _ => rfl
  have hmemR : ∀ a, (∀ ξ : components V (pullback X π₀) R, 0 ≤ lam a ξ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ∈ R := by
    intro a ha
    refine (hKr.mem hPtR).mpr fun ξ hξR hdvr => ?_
    have hξ := (hV.gen hVv hR).mp hξR
    by_cases hU : ∀ b ∈ C.Q, IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)
    · exact (isUnitIn_monomial_of_closure_eq_top C.gen hU a).1
    · push Not at hU
      obtain ⟨b, hb, hbU⟩ := hU
      have hbM := mem_boundaryMonoid_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2 (hQM b hb)
      have hC : IsBoundaryComponent (pullback X π₀) ξ := isBoundaryComponent_of_dvr hB hV hI hGS hξ.1 hbM hbU
      have hξc : ξ ∈ components V (pullback X π₀) R := ⟨hξ.1, hξ.2, hC⟩
      exact (hmemξ ξ hξc a).mpr (ha ⟨ξ, hξc⟩)
  have hinj : Function.Injective lam := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h0 : ∀ ξ : components V (pullback X π₀) R, lam d ξ = 0 := fun ξ => congrFun hd ξ
    have hneg : ∀ ξ : components V (pullback X π₀) R, lam (-d) ξ = 0 := fun ξ => by
      rw [map_neg, Pi.neg_apply, h0 ξ, neg_zero]
    have h1 := hmemR d (fun ξ => by rw [h0 ξ])
    have h2 := hmemR (-d) (fun ξ => by rw [hneg ξ])
    apply hinj0
    refine ⟨h1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_ne_zero _ _, ?_⟩
    rw [← monomial_neg]; exact h2
  have hsurj : Function.Surjective lam := by
    intro f
    have hf : f ∈ monomialLattice V (pullback X π₀) R := by rw [hLat]; trivial
    have hle : monomialLattice V (pullback X π₀) R ≤ lam.range := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨a, -, hma⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial C hm
      refine ⟨a, funext fun ξ => ?_⟩
      obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ.1 ξ.2
      show ord _ ξ.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) = ord _ ξ.1 m
      symm; apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.ord_eq_of_isUnitIn_div_zpow hg hgU hall
      have hg0 := hg.2.1
      have ha0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_ne_zero C.e a
      have e1 : m / g ^ ord (pullback X π₀) ξ.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) =
          (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) * (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a / g ^ ord (pullback X π₀) ξ.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) := by
        field_simp
      rw [e1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul (isUnitIn_of_le ξ.2.2.1 hma) (hexp a)
    exact hle hf
  have hcone : ∀ a, a ∈ C.Q ↔ ∀ ξ, 0 ≤ lam a ξ := by
    intro a; constructor
    · intro ha ξ; exact (hmemξ ξ.1 ξ.2 a).mp (ξ.2.2.1 (hQR a ha))
    · intro ha
      have haR := hmemR a ha
      obtain ⟨a₀', ha₀'Q, -, hrad⟩ := C.bdry
      have hpos : ∀ ξ : components V (pullback X π₀) R, 1 ≤ lam a₀' ξ := by
        intro ξ
        by_contra hlt
        have hnn : 0 ≤ lam a₀' ξ := (hmemξ ξ.1 ξ.2 a₀').mp (ξ.2.2.1 (hQR a₀' ha₀'Q))
        have h0 : lam a₀' ξ = 0 := by omega
        obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ.1 ξ.2
        have hU : IsUnitIn ξ.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀') := by
          have := hexp a₀'; rw [← hlam, h0, zpow_zero, div_one] at this; exact this
        have h1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀' ∈ radicalIn R (pullback X π₀ R) := by
          rw [hrad]; exact ⟨hQR a₀' ha₀'Q, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
        obtain ⟨-, n, hn⟩ := h1
        have h2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀' ^ n ∈ pullback X π₀ ξ.1 := by
          rw [pullback_eq_spanIn_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR ξ.2.1 ξ.2.2.1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.spanIn_subset_of_le ξ.2.2.1 _ hn
        obtain ⟨-, M, hM⟩ := hg.2.2 h2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hM
        change (c : K) * _ = _ at hc
        apply hgU
        have h3 : IsUnitIn ξ.1 (g * c) := by rw [mul_comm, hc, ← pow_mul]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_pow hU _
        exact isUnitIn_of_mul_left hg.1 c.2 h3
      have := hfin.fintype
      let N : ℕ := ∑ ξ : components V (pullback X π₀) R, (lam a ξ).toNat
      have hN : ∀ ξ, lam a ξ ≤ N := by
        intro ξ
        have h1 : (lam a ξ).toNat ≤ N :=
          Finset.single_le_sum (f := fun ξ => (lam a ξ).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ξ)
        omega
      have hNa : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (N • a₀' - a) ∈ R := by
        apply hmemR
        intro ξ
        rw [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
        have := hpos ξ; have := hN ξ
        nlinarith
      have hspan : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀' ^ N ∈ spanIn R {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a} := by
        rw [← monomial_nsmul, show N • a₀' = a + (N • a₀' - a) by abel, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_add, mul_comm]
        exact mul_mem_spanIn hNa (Submodule.subset_span rfl)
      have hMa : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ∈ boundaryMonoid (pullback X π₀) R := by
        refine ⟨haR, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_ne_zero _ _, fun f hf => ?_⟩
        have h1 : f ∈ radicalIn R (pullback X π₀ R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
        rw [hrad] at h1
        obtain ⟨hfR, n, hn⟩ := h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn
        change (c : K) * _ = _ at hc
        refine ⟨hfR, n * N, ?_⟩
        rw [pow_mul, ← hc, mul_pow]
        exact mul_mem_spanIn (R.pow_mem c.2 N) hspan
      obtain ⟨a', ha', hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial C hMa
      have h5 := hinj0 (a - a') (by rw [monomial_sub]; exact hu)
      rw [sub_eq_zero] at h5; rw [h5]; exact ha'
  have : Finite (components V (pullback X π₀) R) := hfin.to_subtype
  obtain ⟨f, hf⟩ := exists_addEquiv_nonneg_iff_of_bijective lam ⟨hinj, hsurj⟩
  exact isSncAt_of_monoid_addEquiv_orthant C f (fun a => (hcone a).trans (hf a).symm)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
