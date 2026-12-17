import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.CenteredChartShrinking
universe u

theorem exists_mem_apply_ne_zero_sub_mem_closure {r : ℕ} (G : Set (Fin r → ℤ)) (φ : (Fin r → ℤ) →+ ℤ) {q : Fin r → ℤ}
    (hq : q ∈ AddSubmonoid.closure G) (hφ : φ q ≠ 0) :
    ∃ g ∈ G, φ g ≠ 0 ∧ q - g ∈ AddSubmonoid.closure G := by
  revert hφ
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => intro hφ; exact ⟨x, hx, hφ, by rw [sub_self]; exact zero_mem _⟩
  | zero => intro hφ; simp at hφ
  | add a b ha hb iha ihb =>
    intro hφ
    by_cases h : φ a = 0
    · have : φ b ≠ 0 := by rw [map_add, h, zero_add] at hφ; exact hφ
      obtain ⟨g, hg, hg0, hgs⟩ := ihb this
      refine ⟨g, hg, hg0, ?_⟩
      have := add_mem ha hgs
      convert this using 1; abel
    · obtain ⟨g, hg, hg0, hgs⟩ := iha h
      refine ⟨g, hg, hg0, ?_⟩
      have := add_mem hgs hb
      convert this using 1; abel

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem exists_notMem_forall_mem_of_not_le {A₀ : Subalgebra k K} {P : Ideal A₀} (hP : P.IsPrime) (s : Finset (Ideal A₀)) :
    ∃ c : A₀, c ∉ P ∧ ∀ 𝔭 ∈ s, ¬ 𝔭 ≤ P → c ∈ 𝔭 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | insert 𝔭 s h𝔭 ih =>
    obtain ⟨c, hcP, hcs⟩ := ih
    by_cases hle : 𝔭 ≤ P
    · refine ⟨c, hcP, fun 𝔮 h𝔮 hn => ?_⟩
      rcases Finset.mem_insert.1 h𝔮 with rfl | h𝔮
      · exact absurd hle hn
      · exact hcs 𝔮 h𝔮 hn
    · obtain ⟨c₁, hc₁, hc₁P⟩ := Set.not_subset.1 hle
      refine ⟨c₁ * c, fun h => (hP.mem_or_mem h).elim hc₁P hcP, fun 𝔮 h𝔮 hn => ?_⟩
      rcases Finset.mem_insert.1 h𝔮 with rfl | h𝔮
      · exact Ideal.mul_mem_right _ _ hc₁
      · exact Ideal.mul_mem_left _ _ (hcs 𝔮 h𝔮 hn)

theorem localizationAt_anti {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)

end

theorem exists_away_exists_ge_nonUnitsIn {k : Type u} [CommRing k] [IsNoetherianRing k] {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {A₀ : Subalgebra k K} (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀) {P : Ideal A₀} (hP : P.IsPrime)
    (𝓔 : Finset (Set A₀)) :
    ∃ c : A₀, c ∉ P ∧ ∀ E ∈ 𝓔, ∀ R' ∈ spec (away A₀ c), (∀ x ∈ E, (x : K) ∈ nonUnitsIn R') →
      ∃ η ∈ spec (away A₀ c), R' ≤ η ∧ localizationAt A₀ P ≤ η ∧ ∀ x ∈ E, (x : K) ∈ nonUnitsIn η := by
  classical
  haveI : IsNoetherianRing A₀ := ((chartAxioms_of_isNoetherianRing k).chart hA₀).1
  have hfin : ∀ E : Set A₀, (Ideal.span E).minimalPrimes.Finite := fun E =>
    Ideal.finite_minimalPrimes_of_isNoetherianRing A₀ _
  obtain ⟨c, hcP, hc⟩ := exists_notMem_forall_mem_of_not_le hP (𝓔.biUnion (fun E => (hfin E).toFinset))
  have hc0 : (c : K) ≠ 0 := ((isUnitIn_localizationAt_iff hP c).2 hcP).2.1
  refine ⟨c, hcP, fun E hE R' hR' hER' => ?_⟩
  have hspec := ((chartAxioms_of_isNoetherianRing k).away_chart hA₀ c.2 hc0).2
  rw [hspec] at hR'
  obtain ⟨⟨P', hP', rfl⟩, hcu⟩ := hR'
  haveI := hP'
  have hcP' : c ∉ P' := (isUnitIn_localizationAt_iff hP' c).1 hcu
  have hJ : Ideal.span E ≤ P' := Ideal.span_le.2 (fun x hx => by
    by_contra hxP; exact (hER' x hx).2 ((isUnitIn_localizationAt_iff hP' x).2 hxP))
  obtain ⟨𝔭, h𝔭, h𝔭le⟩ := Ideal.exists_minimalPrimes_le hJ
  have h𝔭p : 𝔭.IsPrime := h𝔭.1.1
  have hc𝔭 : c ∉ 𝔭 := fun h => hcP' (h𝔭le h)
  have h𝔭P : 𝔭 ≤ P := by
    by_contra hn
    exact hc𝔭 (hc 𝔭 (Finset.mem_biUnion.2 ⟨E, hE, (hfin E).mem_toFinset.2 h𝔭⟩) hn)
  refine ⟨localizationAt A₀ 𝔭, ?_, localizationAt_anti h𝔭le, localizationAt_anti h𝔭P, fun x hx => ?_⟩
  · rw [hspec]; exact ⟨⟨𝔭, h𝔭p, rfl⟩, (isUnitIn_localizationAt_iff h𝔭p c).2 hc𝔭⟩
  · exact ⟨Algebra.subset_adjoin (Or.inl x.2), fun hu => (isUnitIn_localizationAt_iff h𝔭p x).1 hu (h𝔭.1.2 (Ideal.subset_span hx))⟩

theorem exists_isUnitIn_isCentredShrunk_away (k : Type u) [CommRing k] [IsNoetherianRing k] (K : Type u) [Field K] [Algebra k K]
    [FaithfulSMul k K] (A R : Subalgebra k K) (X : Set K) (C : LogCoordinates R X) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R ∈ spec A) :
    ∃ s ∈ A, IsUnitIn R s ∧ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R (away A s) C.Q C.e := by
  classical
  obtain ⟨G, hG, -⟩ := C.fg.exists_minimal_closure_eq
  obtain ⟨u₀, hu₀, hu₀R, hT⟩ := (chartAxioms_of_isNoetherianRing k).spread hR (G.finite_toSet.image (fun g => unitMonomial C.e g))
    (by rintro _ ⟨g, hg, rfl⟩; exact C.mem g (by rw [← hG]; exact AddSubmonoid.subset_closure hg))
  have hB : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A u₀ :=
    unitMonomial_mem_of_closure_eq C.e (G : Set _) hG (fun g hg => hT ⟨g, hg, rfl⟩)
  have hac := (chartAxioms_of_isNoetherianRing k).away_chart hA hu₀ hu₀R.2.1
  have hR₀ : R ∈ spec (away A u₀) := by rw [hac.2]; exact ⟨hR, hu₀R⟩
  obtain ⟨P, hP, hRP⟩ := hR₀
  let E : Finset (Fin C.r → ℤ) → Set (away A u₀) := fun H => {x | ∃ g ∈ H, g ≠ 0 ∧ (x : K) = unitMonomial C.e g}
  obtain ⟨c, hcP, hc⟩ := exists_away_exists_ge_nonUnitsIn hac.1 hP (G.powerset.image E)
  have hcR : IsUnitIn R (c : K) := by rw [hRP]; exact (isUnitIn_localizationAt_iff hP c).2 hcP
  obtain ⟨m, hm, haa⟩ := exists_away_away_eq hu₀ c.2 hu₀R.2.1 hcR.2.1
  refine ⟨u₀ * (u₀ ^ m * c), A.mul_mem hu₀ hm, isUnitIn_mul hu₀R (isUnitIn_mul (isUnitIn_pow hu₀R m) hcR), ?_⟩
  rw [← haa]
  refine ⟨fun a ha ha' => eq_zero_of_mem_of_neg_mem (π := fun _ => X) C ha ha',
    fun q hq hq0 => unitMonomial_mem_nonUnitsIn (π := fun _ => X) C hq hq0, ?_⟩
  intro φ _ _ R' hR' hnon
  have hHE : E (G.filter (fun g => φ g ≠ 0)) ∈ G.powerset.image E :=
    Finset.mem_image.2 ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), rfl⟩
  have hER' : ∀ x ∈ E (G.filter (fun g => φ g ≠ 0)), (x : K) ∈ nonUnitsIn R' := by
    rintro x ⟨g, hg, -, hx⟩
    rw [hx]
    exact hnon g (by rw [← hG]; exact AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_filter.1 hg).1))
      (Finset.mem_filter.1 hg).2
  obtain ⟨η, hη, hR'η, hRη, hEη⟩ := hc _ hHE R' hR' hER'
  refine ⟨η, hη, hR'η, by rw [hRP]; exact hRη, fun q hq hφq => ?_⟩
  have hq' : q ∈ AddSubmonoid.closure (G : Set (Fin C.r → ℤ)) := hG.symm ▸ hq
  obtain ⟨g, hg, hφg, hqg⟩ := exists_mem_apply_ne_zero_sub_mem_closure (r := C.r) (G : Set (Fin C.r → ℤ)) φ hq' hφq
  have hg0 : g ≠ 0 := by rintro rfl; exact hφg (map_zero φ)
  have hgQ : g ∈ C.Q := by rw [← hG]; exact AddSubmonoid.subset_closure hg
  have hgη : unitMonomial C.e g ∈ nonUnitsIn η :=
    hEη ⟨unitMonomial C.e g, hB g hgQ⟩ ⟨g, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hg, hφg⟩, hg0, rfl⟩
  have hAη : away A u₀ ≤ η :=
    (le_away (away A u₀) (c : K)).trans ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hη).2.1
  have e : unitMonomial C.e q = unitMonomial C.e g * unitMonomial C.e (q - g) := by rw [← unitMonomial_add]; congr 1; abel
  rw [e]
  exact mul_mem_nonUnitsIn hgη (hAη (hB _ (by rw [← hG]; exact hqg)))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.CenteredChartShrinking
