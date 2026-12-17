import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ComponentsFacetsCondition
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChartAxioms
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents (unitMonomial_add unitMonomial_zero unitMonomial_ne_zero unitMonomial_neg unitMonomial_nsmul mem_spanIn_singleton_iff
  radicalIn_singleton_subset_of_pow_eq_mul le_of_mem_spec unitMonomial_sub LogRegularOfDVR logRegularOfDVR exists_isUnitIn_div_zpow isChartPoint_and_exists_eq_div_of_isNormalVariety exists_nonneg_isUnitIn_div_zpow_of_nonunits_mem_span not_isUnitIn_of_mem_spanIn_nonUnitsIn)

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.BoundaryComponentsFacets

def HasMonomialStructure {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ) : Prop :=
  (∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q) ∧
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • β) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) →
    ∃ q ∈ Q, (∃ (n : ℕ) (f : Fin r → ℤ), f ∈ Q ∧ IsUnitIn R (unitMonomial e f) ∧ n • α + f - q ∈ Q) ∧
      ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) ∧
  (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialSpanOfSet R e E ∩ monomialSpanOfSet R e E' = monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ unitMonomial e q * f ∈ monomialSpanOfSet R e E} = monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E}) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))

structure IsMonomialChart {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ) : Prop where
  toric : IsToric Q
  αmem : α ∈ Q
  βint : IsInterior Q β
  emem : ∀ q ∈ Q, unitMonomial e q ∈ A
  mono : ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → HasMonomialStructure R Q e α β

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A S : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem unitMonomial_mem_of_mem_spec (T : IsMonomialChart A Q e α β) (hS : S ∈ spec A) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ S :=
  le_of_mem_spec hS (T.emem _ hq)

theorem unitMonomial_mem_monomials_of_rad_eq (T : IsMonomialChart A Q e α β) (hS : S ∈ spec A) {π' : IdealSheaf k K}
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

theorem exists_eq_unit_mul_unitMonomial_of_mem_boundaryMonoid (T : IsMonomialChart A Q e α β) (hS : S ∈ spec A) (hαS : unitMonomial e α ∈ nonUnitsIn S) {π' : IdealSheaf k K}
    (hrad : radicalIn S (π' S) = radicalIn S {unitMonomial e β}) {m : K} (hm : m ∈ boundaryMonoid π' S) :
    ∃ q ∈ Q, ∃ u, IsUnitIn S u ∧ m = u * unitMonomial e q := by
  have hβS : unitMonomial e β ∈ S := unitMonomial_mem_of_mem_spec T hS T.βint.1
  have h1 : unitMonomial e β ∈ radicalIn S (π' S) := by
    rw [hrad]; exact LocalToricChart.subset_radicalIn (by simpa using hβS) (Set.mem_singleton _)
  obtain ⟨-, n, hn⟩ := h1
  obtain ⟨-, n', hn'⟩ := LocalToricChart.spanIn_subset_radicalIn hm.2.2 hn
  obtain ⟨c, hc, hcm⟩ := LocalToricChart.mem_spanIn_singleton.1 hn'
  refine (T.mono S hS hαS).2.2.1 m hm.1 hm.2.1 ⟨n * n', ?_⟩
  rw [mul_comm n n', mul_nsmul, unitMonomial_nsmul, unitMonomial_nsmul, ← pow_mul, mul_comm n' n, pow_mul, hcm,
    mul_div_assoc, div_self hm.2.1, mul_one]
  exact hc

theorem exists_eq_sub_of_isUnitIn_unitMonomial (T : IsMonomialChart A Q e α β) (hS : S ∈ spec A) (hαS : unitMonomial e α ∈ nonUnitsIn S) {b : Fin r → ℤ}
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
    ((T.mono S hS hαS).2.2.2.2.1 E hE c₁ hc₁).1 hmem
  have hbd : c₁ - c₂ = d - b' := by rw [sub_eq_sub_iff_add_eq_add, hdE]; abel
  refine ⟨d, hd, b', hb', ?_, hub', hbd⟩
  have : unitMonomial e d = unitMonomial e (c₁ - c₂) * unitMonomial e b' := by
    rw [← unitMonomial_add, hbd, sub_add_cancel]
  rw [this]; exact LocalToricChart.isUnitIn_mul hu hub'

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem isUnitIn_unitMonomial_div_pow_ord (T : IsMonomialChart A Q e α β) {π' : IdealSheaf k K} {ξ : Subalgebra k K} (hξA : ξ ∈ spec A)
    (hradξ : radicalIn ξ (π' ξ) = radicalIn ξ {unitMonomial e β}) {g : K} (hg : LocalToricChart.IsMonomialGenerator π' ξ g) (a : Fin r → ℤ) :
    IsUnitIn ξ (unitMonomial e a / g ^ (ord π' ξ (unitMonomial e a))) := by
  have hπξ : π' ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hQ : ∀ c ∈ Q, IsUnitIn ξ (unitMonomial e c / g ^ (ord π' ξ (unitMonomial e c))) := fun c hc => by
    obtain ⟨n, hn, hord⟩ := LocalToricChart.exists_ord_eq_of_mem_boundaryMonoid hg (unitMonomial_mem_monomials_of_rad_eq T hξA hradξ hπξ hc)
    rw [hord, zpow_natCast]; exact hn
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_eq_sub_of_closure_eq_top T.toric.2.2 a
  have h := LocalToricChart.isUnitIn_div (hQ c₁ hc₁) (hQ c₂ hc₂)
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have heq : unitMonomial e c₁ / g ^ (ord π' ξ (unitMonomial e c₁)) / (unitMonomial e c₂ / g ^ (ord π' ξ (unitMonomial e c₂))) =
      unitMonomial e (c₁ - c₂) / g ^ (ord π' ξ (unitMonomial e c₁) - ord π' ξ (unitMonomial e c₂)) := by
    rw [unitMonomial_sub, zpow_sub₀ hg0]
    have := unitMonomial_ne_zero e c₂
    field_simp
  rw [heq] at h
  rwa [LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg h]

theorem exists_isFacetFunctional_ord_of_isBoundaryComponent (T : IsMonomialChart A Q e α β) {π' : IdealSheaf k K} {R ξ : Subalgebra k K} (hξA : ξ ∈ spec A)
    (hαξ : unitMonomial e α ∈ nonUnitsIn ξ) (hradξ : radicalIn ξ (π' ξ) = radicalIn ξ {unitMonomial e β}) (hRξ : R ≤ ξ) (hc : IsBoundaryComponent π' ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧
      (∀ a, ord π' ξ (unitMonomial e a) = φ a) ∧ φ α ≠ 0 := by
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hc
  have hπξ : π' ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have hU := isUnitIn_unitMonomial_div_pow_ord T hξA hradξ hg
  have h0 : ∀ a, IsUnitIn ξ (unitMonomial e a) → ord π' ξ (unitMonomial e a) = 0 := fun a ha =>
    LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact ha)
  have hadd : ∀ a b, ord π' ξ (unitMonomial e (a + b)) = ord π' ξ (unitMonomial e a) + ord π' ξ (unitMonomial e b) := fun a b => by
    apply LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg
    have h := LocalToricChart.isUnitIn_mul (hU a) (hU b)
    rwa [show unitMonomial e a / g ^ ord π' ξ (unitMonomial e a) * (unitMonomial e b / g ^ ord π' ξ (unitMonomial e b)) =
      unitMonomial e (a + b) / g ^ (ord π' ξ (unitMonomial e a) + ord π' ξ (unitMonomial e b)) by
        rw [unitMonomial_add, zpow_add₀ hg0]; field_simp] at h
  refine ⟨AddMonoidHom.mk' (fun a => ord π' ξ (unitMonomial e a)) hadd, ⟨fun a ha => ?_, ?_, fun b hb => ?_⟩,
    fun a _ hu => h0 a (LocalToricChart.isUnitIn_mono hRξ hu), fun a => rfl, ?_⟩
  · obtain ⟨n, -, hord⟩ := LocalToricChart.exists_ord_eq_of_mem_boundaryMonoid hg (unitMonomial_mem_monomials_of_rad_eq T hξA hradξ hπξ ha)
    show 0 ≤ ord π' ξ (unitMonomial e a)
    rw [hord]; exact Int.natCast_nonneg n
  · obtain ⟨q, hq, u, hu, hgu⟩ := exists_eq_unit_mul_unitMonomial_of_mem_boundaryMonoid T hξA hαξ hradξ hg.1
    refine ⟨q, hq, ?_⟩
    show ord π' ξ (unitMonomial e q) = 1
    apply LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg
    have : unitMonomial e q / g ^ (1 : ℤ) = u⁻¹ := by
      rw [zpow_one, hgu]; have := hu.2.1; have := unitMonomial_ne_zero e q; field_simp
    rw [this]; exact LocalToricChart.isUnitIn_inv hu
  · change ord π' ξ (unitMonomial e b) = 0 at hb
    have hub : IsUnitIn ξ (unitMonomial e b) := by have := hU b; rwa [hb, zpow_zero, div_one] at this
    obtain ⟨d, hd, b', hb', hud, hub', rfl⟩ := exists_eq_sub_of_isUnitIn_unitMonomial T hξA hαξ hub
    exact ⟨d, hd, b', hb', h0 d hud, h0 b' hub', rfl⟩
  · show ord π' ξ (unitMonomial e α) ≠ 0
    intro h
    have := hU α
    rw [h, zpow_zero, div_one] at this
    exact hαξ.2 this

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.BoundaryComponentsFacets
