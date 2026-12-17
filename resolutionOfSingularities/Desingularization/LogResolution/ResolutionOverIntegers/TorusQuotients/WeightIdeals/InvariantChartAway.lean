import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_away (A : Subalgebra k K) (s : K) : A ≤ away A s := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem inv_mem_away (A : Subalgebra k K) (s : K) : s⁻¹ ∈ away A s :=
  Algebra.subset_adjoin (Set.mem_union_right _ rfl)

theorem isUnitIn_of_le {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsUnitIn A x) : IsUnitIn B x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simp [IsUnitIn, R.one_mem]
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih ha
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem algebraMap_mem_weightZeroPart {E : Subalgebra k K''} {s : K'} (hs : algebraMap K' K'' s ∈ E) :
    algebraMap K' K'' s ∈ weightZeroPart (K' := K') E :=
  ⟨s, by simpa [comapBase] using hs, by simp⟩

theorem isWeightInvariant_away [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {T : K''} {E : Subalgebra k K''} {s : K'}
    (hs : algebraMap K' K'' s ∈ E) (hs0 : algebraMap K' K'' s ≠ 0) (hI : IsWeightInvariant (K' := K') T E) :
    IsWeightInvariant (K' := K') T (away E (algebraMap K' K'' s)) := by
  intro x hx
  obtain ⟨n, hn⟩ := (hB.mem_away hs hs0).1 hx
  have hspan := hI _ hn
  set u : K'' := ((algebraMap K' K'' s) ^ n)⁻¹
  have hux : x = u * ((algebraMap K' K'' s) ^ n * x) := by
    simp only [u]
    field_simp
  have hmap : x ∈ Submodule.map (LinearMap.mulLeft k u)
      (Submodule.span k {g | g ∈ E ∧ ∃ l, HasWeight (K' := K') T l g}) :=
    ⟨_, hspan, by simp only [LinearMap.mulLeft_apply]; exact hux.symm⟩
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨g, ⟨hgE, l, a, rfl⟩, rfl⟩
  refine ⟨(hB.mem_away hs hs0).2 ⟨n, ?_⟩, l, a / s ^ n, ?_⟩
  · simp only [LinearMap.mulLeft_apply, u]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), one_mul]
    exact hgE
  · simp only [LinearMap.mulLeft_apply, u, map_div₀, map_pow]
    ring

theorem invariantChartSetting_away [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {c f : K'}
    (hT : InvariantChartSetting p T E r c f) {s : K'} (hs : algebraMap K' K'' s ∈ E) (hs0 : algebraMap K' K'' s ≠ 0) :
    InvariantChartSetting p T (away E (algebraMap K' K'' s)) r c f := by
  have hsp := (hB.away_chart hT.chart hs hs0).2
  have hsub : ∀ R ∈ spec (away E (algebraMap K' K'' s)), R ∈ spec E := by
    intro R hR
    rw [hsp] at hR
    exact hR.1
  exact
  { tr := hT.tr
    top := hT.top
    pos := hT.pos
    chart := (hB.away_chart hT.chart hs hs0).1
    inv := isWeightInvariant_away hB hs hs0 hT.inv
    unit := isUnitIn_of_le (le_away _ _) hT.unit
    f_mem := le_away _ _ hT.f_mem
    f_ne := hT.f_ne
    T_mem := le_away _ _ hT.T_mem
    T_div := fun R hR => hT.T_div R (hsub R hR)
    p_mem := fun R hR => hT.p_mem R (hsub R hR)
    snc := fun R hR => hT.snc R (hsub R hR) }
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization
