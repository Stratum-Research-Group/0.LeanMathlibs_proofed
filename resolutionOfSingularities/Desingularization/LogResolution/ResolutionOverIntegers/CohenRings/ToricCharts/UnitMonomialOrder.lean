import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartFaceIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mm : ℕ} {sb : Fin ee → Λ} {tt : Fin mm → Λ} {ph : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem unitMonomial_mem_of_mem_spec (T : SubalgebraToricChart p A Q e α) {S : Subalgebra Λ K} (hS : S ∈ spec A) {q : Fin r → ℤ} (hq : q ∈ Q) :
    unitMonomial e q ∈ S :=
  le_of_mem_spec hS (T.emem q hq)

theorem exists_eq_isUnitIn_mul_unitMonomial (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {S : Subalgebra Λ K} (hS : S ∈ spec A) {π : IdealSheaf Λ K}
    (hrad : radicalIn S (π S) = radicalIn S {unitMonomial e α}) {m : K} (hm : m ∈ boundaryMonoid π S) :
    ∃ q ∈ Q, ∃ u, IsUnitIn S u ∧ m = u * unitMonomial e q := by
  have hαS : unitMonomial e α ∈ S := unitMonomial_mem_of_mem_spec T hS T.αint.1
  have h1 : unitMonomial e α ∈ radicalIn S (π S) := by
    rw [hrad]; exact LocalToricChart.subset_radicalIn (by simpa using hαS) (Set.mem_singleton _)
  obtain ⟨-, n, hn⟩ := h1
  obtain ⟨-, n', hn'⟩ := LocalToricChart.spanIn_subset_radicalIn hm.2.2 hn
  obtain ⟨c, hc, hcm⟩ := LocalToricChart.mem_spanIn_singleton.1 hn'
  refine (hM p κ red ee mm sb tt ph hB K A Q e α hnu T S hS).2.2.1 m hm.1 hm.2.1 ⟨n * n', ?_⟩
  rw [mul_comm n n', mul_nsmul, unitMonomial_nsmul, unitMonomial_nsmul, ← pow_mul, mul_comm n' n, pow_mul, hcm,
    mul_div_assoc, div_self hm.2.1, mul_one]
  exact hc

theorem exists_mem_sub_of_isUnitIn_unitMonomial (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {S : Subalgebra Λ K} (hS : S ∈ spec A) {b : Fin r → ℤ} (hu : IsUnitIn S (unitMonomial e b)) :
    ∃ d ∈ Q, ∃ b' ∈ Q, IsUnitIn S (unitMonomial e d) ∧ IsUnitIn S (unitMonomial e b') ∧ b = d - b' := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_eq_sub_of_closure_eq_top T.toric.2.2 b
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
    ((hM p κ red ee mm sb tt ph hB K A Q e α hnu T S hS).2.2.2.1 E hE c₁ hc₁).1 hmem
  have hbd : c₁ - c₂ = d - b' := by rw [sub_eq_sub_iff_add_eq_add, hdE]; abel
  refine ⟨d, hd, b', hb', ?_, hub', hbd⟩
  have : unitMonomial e d = unitMonomial e (c₁ - c₂) * unitMonomial e b' := by
    rw [← unitMonomial_add, hbd, sub_add_cancel]
  rw [this]; exact LocalToricChart.isUnitIn_mul hu hub'

theorem unitMonomial_mem_monomials_of_radical_eq (T : SubalgebraToricChart p A Q e α) {S : Subalgebra Λ K} (hS : S ∈ spec A) {π : IdealSheaf Λ K}
    (hrad : radicalIn S (π S) = radicalIn S {unitMonomial e α}) (hπS : π S ⊆ S) {q : Fin r → ℤ} (hq : q ∈ Q) :
    unitMonomial e q ∈ boundaryMonoid π S := by
  refine ⟨unitMonomial_mem_of_mem_spec T hS hq, unitMonomial_ne_zero e q, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn S (π S) := LocalToricChart.subset_radicalIn hπS hf
  rw [hrad] at hf'
  obtain ⟨hfS, n, hfn⟩ := hf'
  obtain ⟨g, hg, hgf⟩ := LocalToricChart.mem_spanIn_singleton.1 hfn
  obtain ⟨m, hm⟩ := T.αint.2 q hq
  have hb : unitMonomial e (m • α - q) ∈ S := unitMonomial_mem_of_mem_spec T hS hm
  refine ⟨hfS, n * m, LocalToricChart.mem_spanIn_singleton.2 ⟨g ^ m * unitMonomial e (m • α - q), S.mul_mem (S.pow_mem hg m) hb, ?_⟩⟩
  rw [pow_mul, hgf, mul_pow, ← unitMonomial_nsmul, mul_assoc, ← unitMonomial_add, sub_add_cancel]

theorem isUnitIn_unitMonomial_div_pow_ord (T : SubalgebraToricChart p A Q e α) {π : IdealSheaf Λ K} {ξ : Subalgebra Λ K} (hξA : ξ ∈ spec A)
    (hradξ : radicalIn ξ (π ξ) = radicalIn ξ {unitMonomial e α}) {g : K} (hg : LocalToricChart.IsMonomialGenerator π ξ g) (a : Fin r → ℤ) :
    IsUnitIn ξ (unitMonomial e a / g ^ (ord π ξ (unitMonomial e a))) := by
  have hπξ : π ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hQ : ∀ c ∈ Q, IsUnitIn ξ (unitMonomial e c / g ^ (ord π ξ (unitMonomial e c))) := fun c hc => by
    obtain ⟨n, hn, hord⟩ := LocalToricChart.exists_ord_eq_of_mem_boundaryMonoid hg (unitMonomial_mem_monomials_of_radical_eq T hξA hradξ hπξ hc)
    rw [hord, zpow_natCast]; exact hn
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_eq_sub_of_closure_eq_top T.toric.2.2 a
  have h := LocalToricChart.isUnitIn_div (hQ c₁ hc₁) (hQ c₂ hc₂)
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have heq : unitMonomial e c₁ / g ^ (ord π ξ (unitMonomial e c₁)) / (unitMonomial e c₂ / g ^ (ord π ξ (unitMonomial e c₂))) =
      unitMonomial e (c₁ - c₂) / g ^ (ord π ξ (unitMonomial e c₁) - ord π ξ (unitMonomial e c₂)) := by
    rw [unitMonomial_sub, zpow_sub₀ hg0]
    have := unitMonomial_ne_zero e c₂
    field_simp
  rw [heq] at h
  rwa [LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg h]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders
