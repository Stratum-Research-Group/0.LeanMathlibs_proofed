import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FacePrimeIdeal
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces

universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}

variable {K : Type u} [Field K] [Algebra k K]

theorem exists_pow_eq_mul_and_eq_unit_mul_monomial [FaithfulSMul k K] (hMo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k)
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
    {A1 : Subalgebra k K} (T1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A1 Q e α) {π : IdealSheaf k K}
    {R' : Subalgebra k K} (hR' : R' ∈ spec A1) (hpr : π R' = spanIn R' {unitMonomial e α}) {m : K}
    (hm : m ∈ boundaryMonoid π R') : (∃ n : ℕ, ∃ c ∈ R', unitMonomial e α ^ n = c * m) ∧
      ∃ q ∈ Q, ∃ u, IsUnitIn R' u ∧ m = u * unitMonomial e q := by
  have h1 : unitMonomial e α ∈ π R' := by
    rw [hpr]
    exact mem_spanIn_of_mem rfl
  obtain ⟨-, n, hn⟩ := hm.2.2 h1
  obtain ⟨c, hc0⟩ := Submodule.mem_span_singleton.1 hn
  have hc : (c : K) * m = unitMonomial e α ^ n := by
    rw [← hc0]
    rfl
  refine ⟨⟨n, c, c.2, hc.symm⟩, ?_⟩
  have hMo' := hMo p κ red ee mt sb t ph hW0 K A1 Q e α hpu T1 R' hR'
  refine hMo'.2.2.1 m hm.1 hm.2.1 ⟨n, ?_⟩
  rw [unitMonomial_nsmul, ← hc, mul_div_assoc, div_self hm.2.1, mul_one]
  exact c.2

theorem monomial_mem_span_of_mem_span_of_le [FaithfulSMul k K] (hMo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k)
    (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
    {A1 : Subalgebra k K} (T1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A1 Q e α) {π : IdealSheaf k K}
    (hprin : ∀ R' ∈ spec A1, π R' = spanIn R' {unitMonomial e α})
    {R'' ξ : Subalgebra k K} (hR'' : R'' ∈ spec A1) (hξ : ξ ∈ spec A1) (hle : R'' ≤ ξ)
    (hU : ∀ b ∈ Q, IsUnitIn ξ (unitMonomial e b) → IsUnitIn R'' (unitMonomial e b))
    {M : Set K} (hM : M ⊆ boundaryMonoid π R'') {q : Fin r → ℤ} (hq : q ∈ Q) (hqξ : unitMonomial e q ∈ spanIn ξ M) :
    unitMonomial e q ∈ spanIn R'' M := by
  have hMo'' := hMo p κ red ee mt sb t ph hW0 K A1 Q e α hpu T1 R'' hR''
  have hMoξ := hMo p κ red ee mt sb t ph hW0 K A1 Q e α hpu T1 ξ hξ
  have hform : ∀ m ∈ M, ∃ q ∈ Q, ∃ u, IsUnitIn R'' u ∧ m = u * unitMonomial e q := fun m hm =>
    (exists_pow_eq_mul_and_eq_unit_mul_monomial hMo hW0 hpu T1 hR'' (hprin R'' hR'') (hM hm)).2
  choose! qm hqm um hum hmeq using hform
  set E : Set (Fin r → ℤ) := {x | x ∈ Q ∧ ∃ m ∈ M, x - qm m ∈ Q} with hEdef
  have hE : IsMonoidIdeal Q E := ⟨fun x hx => hx.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, by
    obtain ⟨m, hm, h⟩ := ha.2
    exact ⟨m, hm, by rw [show a + b - qm m = (a - qm m) + b by abel]; exact Q.add_mem h hb⟩⟩⟩
  have hMξE : spanIn ξ M ⊆ monomialSpanOfSet ξ e E := by
    apply spanIn_subset_of_subset
    intro m hm
    have : um m * unitMonomial e (qm m) ∈ monomialSpanOfSet ξ e E :=
      mul_mem_spanIn (hle (hum m hm).1) (mem_spanIn_of_mem ⟨qm m, ⟨hqm m hm, m, hm, by rw [sub_self]; exact Q.zero_mem⟩, rfl⟩)
    rwa [← hmeq m hm] at this
  obtain ⟨b, hb, hbu, hqb⟩ := (hMoξ.2.2.2.1 E hE q hq).1 (hMξE hqξ)
  have h2 : unitMonomial e q ∈ monomialSpanOfSet R'' e E := (hMo''.2.2.2.1 E hE q hq).2 ⟨b, hb, hU b hb hbu, hqb⟩
  refine spanIn_subset_of_subset ?_ h2
  rintro _ ⟨x, ⟨hxQ, m, hm, hxm⟩, rfl⟩
  have h3 : (um m)⁻¹ * m = unitMonomial e (qm m) := by
    rw [inv_mul_eq_iff_eq_mul₀ (hum m hm).2.1]
    exact hmeq m hm
  have h4 : unitMonomial e x = unitMonomial e (x - qm m) * ((um m)⁻¹ * m) := by
    rw [h3, ← ToricChart.ConvexFaceDuality.unitMonomial_add, sub_add_cancel]
  rw [h4]
  exact mul_mem_spanIn (monomial_mem_of_mem_spec T1 hR'' hxm) (mul_mem_spanIn (hum m hm).2.2 (mem_spanIn_of_mem hm))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullChart
