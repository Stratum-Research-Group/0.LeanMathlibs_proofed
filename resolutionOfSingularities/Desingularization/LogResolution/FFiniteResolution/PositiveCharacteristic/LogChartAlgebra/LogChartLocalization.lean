import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem mem_spanIn_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ spanIn R T ↔ (⟨x, hx⟩ : R) ∈ Ideal.span ((Subtype.val : R → K) ⁻¹' T) := by
  have key : (Submodule.span R T : Submodule R K) =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R ((Subtype.val : R → K) ⁻¹' T)) := by
    rw [Submodule.map_span]
    congr 1
    ext y; constructor
    · intro hy; exact ⟨⟨y, hT hy⟩, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  unfold spanIn
  rw [key]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = ⟨x, hx⟩ := Subtype.ext (by simpa using hzx)
    rwa [← this]
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ radicalIn R T ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span ((Subtype.val : R → K) ⁻¹' T)).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    have := (mem_spanIn_iff hT hxn).1 hn
    convert this using 1
  · rintro ⟨n, hn⟩
    refine ⟨hx, n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    rw [mem_spanIn_iff hT hxn]
    convert hn using 1

theorem radicalIn_eq_of_mem {R : Subalgebra k K} {T₁ T₂ : Set K} (h₁ : T₁ ⊆ R) (h₂ : T₂ ⊆ R)
    (a : ∀ t ∈ T₁, t ∈ radicalIn R T₂) (b : ∀ t ∈ T₂, t ∈ radicalIn R T₁) : radicalIn R T₁ = radicalIn R T₂ := by
  have le : ∀ {U V : Set K}, U ⊆ R → V ⊆ R → (∀ t ∈ U, t ∈ radicalIn R V) →
      (Ideal.span ((Subtype.val : R → K) ⁻¹' U)).radical ≤
        (Ideal.span ((Subtype.val : R → K) ⁻¹' V)).radical := by
    intro U V hU hV h
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro z hz
    exact (mem_radicalIn_iff hV z.2).1 (h z hz)
  ext x
  constructor
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radicalIn_iff h₁ hxR] at hx
    rw [mem_radicalIn_iff h₂ hxR]
    exact le h₁ h₂ a hx
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radicalIn_iff h₂ hxR] at hx
    rw [mem_radicalIn_iff h₁ hxR]
    exact le h₂ h₁ b hx

section
variable {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)

theorem generators_subset_nonUnitsIn : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ⊆ nonUnitsIn R := by
  intro x hx; rw [C.maxl]; exact Submodule.subset_span hx

theorem laurentMonomial_mem_nonUnitsIn {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (h0 : a ≠ 0) : laurentMonomial C.e a ∈ nonUnitsIn R :=
  generators_subset_nonUnitsIn C (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnitsIn C ha h0).1

end

theorem laurentMonomial_mem_of_closure {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (B : Subalgebra k K)
    {G : Set (Fin r → ℤ)} (hG : AddSubmonoid.closure G = Q) (h : ∀ g ∈ G, laurentMonomial e g ∈ B) :
    ∀ a ∈ Q, laurentMonomial e a ∈ B := by
  intro a ha
  rw [← hG] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [laurentMonomial_zero]; exact B.one_mem
  | add x y _ _ hx hy => rw [laurentMonomial_add]; exact B.mul_mem hx hy

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {B R : Subalgebra k K} (h : R ∈ spec B) : B ≤ R :=
  (hB.spec_iff.1 h).2.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts
