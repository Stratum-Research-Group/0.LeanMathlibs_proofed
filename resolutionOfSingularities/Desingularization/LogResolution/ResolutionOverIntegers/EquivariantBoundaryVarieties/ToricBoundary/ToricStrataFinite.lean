import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceGenerization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma monomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a + b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial, zpow_add, Finset.prod_mul_distrib]

lemma monomial_zero {r : ℕ} (e : Fin r → Kˣ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e 0 = 1 := by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial]

lemma monomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ≠ 0 := Units.ne_zero _

lemma isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

lemma isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

lemma spanIn_mono {R : Subalgebra k K} {S S' : Set K} (h : S ⊆ S') : spanIn R S ⊆ spanIn R S' :=
  Submodule.span_mono h

lemma mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x z : K} (hx : x ∈ R) (hz : z ∈ spanIn R S) :
    x * z ∈ spanIn R S := by
  have h3 := Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) hz
  rwa [Subalgebra.smul_def] at h3

lemma mem_span_of_mem_spanIn {A : Subalgebra k K} {S : Set A} {z : A}
    (h : (z : K) ∈ spanIn A ((↑) '' S)) : z ∈ Ideal.span S := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h' : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) := by rw [← e1]; exact h
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp h'
  have : w = z := Subtype.val_injective (by simpa using hwz)
  rw [← this]; exact hw

lemma monomial_mem {π : IdealSheaf k K} {A : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hL : IsToricChart π A e Q) {a : Fin r → ℤ}
    (ha : a ∈ Q) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ∈ A := by
  exact hL.2.2.1 a ha

lemma isUnitIn_or_mem_spanIn_of_mem_closure {R : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Gs : Finset (Fin r → ℤ)}
    (hR : ∀ a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ)), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ∈ R) {a : Fin r → ℤ}
    (ha : a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ))) :
    IsUnitIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a) ∨ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ∈ spanIn R {f | ∃ g ∈ Gs, ¬ IsUnitIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g) ∧ f = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g} := by
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    by_cases h : IsUnitIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e x)
    · exact Or.inl h
    · exact Or.inr (Submodule.subset_span ⟨x, hx, h, rfl⟩)
  | zero => left; rw [monomial_zero]; exact isUnitIn_one R
  | add x y hx hy ihx ihy =>
    rw [monomial_add]
    rcases ihx with h1 | h1
    · rcases ihy with h2 | h2
      · exact Or.inl (isUnitIn_mul h1 h2)
      · exact Or.inr (mul_mem_spanIn (hR x hx) h2)
    · right; rw [mul_comm]; exact mul_mem_spanIn (hR y hy) h1
end
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem finite_setOf_isStratum_of_isToricChart (hB : ChartAxioms k)
    {π : IdealSheaf k K} {A : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hL : IsToricChart π A e Q) :
    {η | η ∈ spec A ∧ IsStratum π η}.Finite := by
  classical
  obtain ⟨Gs, hGs, -⟩ := hL.2.1.exists_minimal_closure_eq
  have : IsNoetherianRing A := (hB.chart hL.1).1
  have hmemQ : ∀ a ∈ Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ∈ A := fun a ha => monomial_mem hL ha
  have hcl : ∀ {a}, a ∈ Q → a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ)) := by
    intro a ha; rw [hGs]; exact ha
  have hcl' : ∀ {a}, a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ)) → a ∈ Q := by
    intro a ha; rw [← hGs]; exact ha
  let I : Finset (Fin r → ℤ) → Ideal A := fun T => Ideal.span {x : A | ∃ g ∈ T, (x : K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g}
  have hsub : {η | η ∈ spec A ∧ IsStratum π η} ⊆
      ⋃ T ∈ (↑Gs.powerset : Set (Finset (Fin r → ℤ))), (localizationAt A) '' (I T).minimalPrimes := by
    rintro η ⟨hη, hst⟩
    obtain ⟨-, hLoc⟩ := hB.spec_iff.mp hη
    have hAη : A ≤ η := hLoc.1
    obtain ⟨p, hp, hpU, hpη, -⟩ := hB.atPrime hAη hη
    have hPt : IsChartPoint η := ⟨A, hL.1, hη⟩
    obtain ⟨C, φ, hCQ, hφU⟩ := (hL.2.2.2 η hη)
    let Mset : Set K := {f | ∃ g ∈ Gs, ¬ IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g) ∧ f = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g}
    have step1 : ∀ m ∈ nonUnitsIn η, m ∈ boundaryMonoid π η → m ∈ spanIn η Mset := by
      intro m hm hmM
      obtain ⟨b, hb, hbU⟩ := exists_isUnitIn_div_monomial C hmM
      rw [hCQ] at hb
      obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
      have hc0 := monomial_ne_zero C.e (φ a)
      have ha0 := monomial_ne_zero e a
      have hu : IsUnitIn η (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a) := by
        have h1 := isUnitIn_div hbU (hφU a)
        have h2 : m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (φ a) / (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (φ a)) = m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a := by
          field_simp
        rwa [h2] at h1
      have hea : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ∈ spanIn η Mset := by
        rcases isUnitIn_or_mem_spanIn_of_mem_closure (R := η) (Gs := Gs) (fun a ha => hAη (hmemQ a (hcl' ha))) (hcl ha) with h | h
        · exfalso; apply hm.2
          have := isUnitIn_mul hu h
          rwa [div_mul_cancel₀ _ ha0] at this
        · exact h
      have hm' : m = (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a := (div_mul_cancel₀ _ ha0).symm
      rw [hm']
      exact mul_mem_spanIn hu.1 hea
    have step2 : ∀ x ∈ nonUnitsIn η, ∃ n : ℕ, x ^ n ∈ spanIn η Mset := by
      intro x hx
      obtain ⟨-, n, hn⟩ := hst.2 hx
      refine ⟨n, (Submodule.span_le.mpr ?_) hn⟩
      rintro m ⟨hm1, hm2⟩
      exact step1 m hm1 hm2
    let T := Gs.filter (fun g => ¬ IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g))
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨T, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), p, ?_, hpη.symm⟩
    refine ⟨⟨hp, ?_⟩, fun q hq hqp => ?_⟩
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, hx⟩
      rw [SetLike.mem_coe, hpU, hx]
      exact (Finset.mem_filter.mp hg).2
    · intro x hx
      have hxN : (x : K) ∈ nonUnitsIn η := ⟨hAη x.2, (hpU x).mp hx⟩
      obtain ⟨n, hn⟩ := step2 _ hxN
      obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc hLoc).mp hn
      have hbI : (⟨b, hbA⟩ : A) * x ^ n ∈ I T := by
        apply mem_span_of_mem_spanIn
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
        refine spanIn_mono ?_ hb
        rintro f ⟨g, hg, hgU, rfl⟩
        exact ⟨⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e g, hmemQ g (hcl' (AddSubmonoid.subset_closure hg))⟩,
          ⟨g, Finset.mem_filter.mpr ⟨hg, hgU⟩, rfl⟩, rfl⟩
      have hbq : (⟨b, hbA⟩ : A) ∉ q := fun h => ((hpU _).mp (hqp h)) hbU
      exact hq.1.mem_of_pow_mem n ((hq.1.mem_or_mem (hq.2 hbI)).resolve_left hbq)
  refine (Set.Finite.biUnion (Gs.powerset.finite_toSet) fun T _ =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A (I T)).image _).subset hsub
end
end MonomialCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
