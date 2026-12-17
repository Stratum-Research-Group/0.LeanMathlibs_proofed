import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg, div_eq_mul_inv]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A S : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem unitMonomial_mem_of_mem_spec (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hS : S ∈ spec A) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ S :=
  le_of_mem_spec hS (unitMonomial_mem_chart T hq)

theorem unitMonomial_mem_boundaryMonoid (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hS : S ∈ spec A) {π' : IdealSheaf k K}
    (hrad : radicalIn S (π' S) = radicalIn S {unitMonomial e β}) (hπS : π' S ⊆ S) {q : Fin r → ℤ} (hq : q ∈ Q) :
    unitMonomial e q ∈ boundaryMonoid π' S := by
  refine ⟨unitMonomial_mem_of_mem_spec T hS hq, unitMonomial_ne_zero e q, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn S (π' S) := LocalToricChart.subset_radicalIn hπS hf
  rw [hrad] at hf'
  obtain ⟨hfS, n, hfn⟩ := hf'
  obtain ⟨g, hg, hgf⟩ := LocalToricChart.mem_spanIn_singleton.1 hfn
  obtain ⟨m, hm⟩ := T.βint.2 q hq
  have hb : unitMonomial e (m • β - q) ∈ S := unitMonomial_mem_of_mem_spec T hS hm
  refine ⟨hfS, n * m, LocalToricChart.mem_spanIn_singleton.2 ⟨g ^ m * unitMonomial e (m • β - q), S.mul_mem (S.pow_mem hg m) hb, ?_⟩⟩
  rw [pow_mul, hgf, mul_pow, ← unitMonomial_nsmul, mul_assoc, ← unitMonomial_add, sub_add_cancel]

theorem exists_eq_unit_mul_unitMonomial (hM : ChartMonomialExpansionProperties k) (hp : p.Prime) (hnu : ¬ IsUnit (p : k))
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hS : S ∈ spec A) (hαS : unitMonomial e α ∈ nonUnitsIn S) {π' : IdealSheaf k K}
    (hrad : radicalIn S (π' S) = radicalIn S {unitMonomial e β}) {m : K} (hm : m ∈ boundaryMonoid π' S) :
    ∃ q ∈ Q, ∃ u, IsUnitIn S u ∧ m = u * unitMonomial e q := by
  have hβS : unitMonomial e β ∈ S := unitMonomial_mem_of_mem_spec T hS T.βint.1
  have h1 : unitMonomial e β ∈ radicalIn S (π' S) := by
    rw [hrad]; exact LocalToricChart.subset_radicalIn (by simpa using hβS) (Set.mem_singleton _)
  obtain ⟨-, n, hn⟩ := h1
  obtain ⟨-, n', hn'⟩ := LocalToricChart.spanIn_subset_radicalIn hm.2.2 hn
  obtain ⟨c, hc, hcm⟩ := LocalToricChart.mem_spanIn_singleton.1 hn'
  refine (hM K A p Q e α β hp hnu T S hS hαS).2.2.1 m hm.1 hm.2.1 ⟨n * n', ?_⟩
  rw [mul_comm n n', mul_nsmul, unitMonomial_nsmul, unitMonomial_nsmul, ← pow_mul, mul_comm n' n, pow_mul, hcm,
    mul_div_assoc, div_self hm.2.1, mul_one]
  exact hc

theorem exists_sub_eq_of_isUnitIn_unitMonomial (hM : ChartMonomialExpansionProperties k) (hp : p.Prime) (hnu : ¬ IsUnit (p : k))
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hS : S ∈ spec A) (hαS : unitMonomial e α ∈ nonUnitsIn S) {b : Fin r → ℤ}
    (hu : IsUnitIn S (unitMonomial e b)) :
    ∃ d ∈ Q, ∃ b' ∈ Q, IsUnitIn S (unitMonomial e d) ∧ IsUnitIn S (unitMonomial e b') ∧ b = d - b' := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_eq_sub_of_closure_eq_top T.toric.2.2 b
  let E : Set (Fin r → ℤ) := {x | ∃ d ∈ Q, x = c₂ + d}
  have hE : IsMonoidIdeal Q E := ⟨fun x ⟨d, hd, hx⟩ => hx ▸ Q.add_mem hc₂ hd,
    fun x ⟨d, hd, hx⟩ y hy => ⟨d + y, Q.add_mem hd hy, by rw [hx, add_assoc]⟩⟩
  have hmem : unitMonomial e c₁ ∈ monomialSpanOfSet S e E := by
    have h2 : unitMonomial e c₁ = unitMonomial e (c₁ - c₂) * unitMonomial e c₂ := by
      rw [unitMonomial_sub, div_mul_cancel₀ _ (unitMonomial_ne_zero e c₂)]
    rw [h2]
    unfold monomialSpanOfSet spanIn
    exact Submodule.smul_mem _ (⟨_, hu.1⟩ : S) (Submodule.subset_span ⟨c₂, ⟨0, Q.zero_mem, by simp⟩, rfl⟩)
  obtain ⟨b', hb', hub', d, hd, hdE⟩ :=
    ((hM K A p Q e α β hp hnu T S hS hαS).2.2.2.2.1 E hE c₁ hc₁).1 hmem
  have hbd : c₁ - c₂ = d - b' := by rw [sub_eq_sub_iff_add_eq_add, hdE]; abel
  refine ⟨d, hd, b', hb', ?_, hub', hbd⟩
  have : unitMonomial e d = unitMonomial e (c₁ - c₂) * unitMonomial e b' := by
    rw [← unitMonomial_add, hbd, sub_add_cancel]
  rw [this]; exact LocalToricChart.isUnitIn_mul hu hub'

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
