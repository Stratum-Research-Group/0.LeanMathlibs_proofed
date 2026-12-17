import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
namespace IdealOperations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_powIdeal {J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ J R) (n : ℕ) : (1 : K) ∈ powIdeal J n R := by
  have := Submodule.pow_mem_pow (Submodule.span R (J R)) (Submodule.subset_span h : (1 : K) ∈ Submodule.span R (J R)) n
  rw [one_pow] at this
  exact this

theorem isPrincipalAt_powIdeal {J : IdealSheaf k K} {R : Subalgebra k K} (h : IsPrincipalAt J R) (n : ℕ) : IsPrincipalAt (powIdeal J n) R := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g ^ n, ?_⟩
  show ((Submodule.span R (J R) ^ n : Submodule R K) : Set K) = ((Submodule.span R {g ^ n} : Submodule R K) : Set K)
  have e : Submodule.span R (J R) = Submodule.span R {g} := by
    rw [hg]; exact Submodule.span_eq _
  rw [e, Submodule.span_pow, Set.singleton_pow]

theorem pow_le_pow_left {R : Subalgebra k K} {I J : Submodule R K} (h : I ≤ J) : ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => le_rfl
  | n + 1 => by rw [pow_succ, pow_succ]; exact mul_le_mul' (pow_le_pow_left h n) h

theorem span_le_one_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Submodule.span R S ≤ 1 := by
  rw [Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, Submodule.mem_one]
  exact ⟨⟨x, h hx⟩, rfl⟩

theorem spanIn_union_eq_left_of_subset {R : Subalgebra k K} {A B : Set K} (hA : spanIn R A = A) (hB : B ⊆ A) :
    spanIn R (A ∪ B) = A := by
  rw [Set.union_eq_self_of_subset_right hB]; exact hA

theorem spanIn_union_eq_right_of_subset {R : Subalgebra k K} {A B : Set K} (hB : spanIn R B = B) (hA : A ⊆ B) :
    spanIn R (A ∪ B) = B := by
  rw [Set.union_eq_self_of_subset_left hA]; exact hB

theorem spanIn_spanIn {R : Subalgebra k K} (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  show ((Submodule.span R ((Submodule.span R S : Submodule R K) : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]; rfl

theorem spanIn_powIdeal {J : IdealSheaf k K} {R : Subalgebra k K} (n : ℕ) : spanIn R (powIdeal J n R) = powIdeal J n R := by
  show ((Submodule.span R ((Submodule.span R (J R) ^ n : Submodule R K) : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]; rfl

theorem subset_or_subset_of_span_union_eq_span_singleton {R : Subalgebra k K} {A B : Set K} {g : K} (hR : IsLocalSubalgebra R) (hA : spanIn R A = A)
    (hB : spanIn R B = B) (h : spanIn R (A ∪ B) = spanIn R {g}) : A ⊆ B ∨ B ⊆ A := by
  have hsub : ∀ {x : K}, x ∈ spanIn R (A ∪ B) → x ∈ Submodule.span R ({g} : Set K) := fun hx => by
    rw [h] at hx; exact hx
  have hgmem : g ∈ Submodule.span R (A ∪ B) := by
    have : g ∈ spanIn R {g} := Submodule.subset_span rfl
    rw [← h] at this; exact this
  rw [Submodule.span_union] at hgmem
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hgmem
  have hxA : x ∈ A := by rw [← hA]; exact hx
  have hyB : y ∈ B := by rw [← hB]; exact hy
  have hxg := hsub (Submodule.subset_span (Or.inl hxA))
  have hyg := hsub (Submodule.subset_span (Or.inr hyB))
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hxg
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 hyg
  have hα' : (α : K) * g = x := hα
  have hβ' : (β : K) * g = y := hβ
  by_cases hg : g = 0
  · subst hg
    left
    intro f hf
    have := hsub (Submodule.subset_span (Or.inl hf))
    rw [Submodule.mem_span_singleton] at this
    obtain ⟨r, hr⟩ := this
    have hf0 : f = 0 := by rw [← hr]; exact smul_zero r
    rw [hf0, ← hB]; exact Submodule.zero_mem _
  · have hab : (α : K) + β = 1 := by
      have e : ((α : K) + β) * g = 1 * g := by rw [add_mul, hα', hβ', one_mul]; exact hxy
      exact mul_right_cancel₀ hg e
    rcases hR α α.2 with hu | hu
    · right
      have hgA : g ∈ A := by
        have e : g = (α : K)⁻¹ * x := by rw [← hα', ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
        rw [← hA]
        have := Submodule.smul_mem (Submodule.span R A) (⟨(α : K)⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hxA)
        rw [e]; exact this
      intro f hf
      have := hsub (Submodule.subset_span (Or.inr hf))
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
      rw [← hr, ← hA]
      exact Submodule.smul_mem _ r (Submodule.subset_span hgA)
    · left
      have hβe : (1 : K) - α = β := by rw [← hab]; ring
      rw [hβe] at hu
      have hgB : g ∈ B := by
        have e : g = (β : K)⁻¹ * y := by rw [← hβ', ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
        rw [← hB]
        have := Submodule.smul_mem (Submodule.span R B) (⟨(β : K)⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hyB)
        rw [e]; exact this
      intro f hf
      have := hsub (Submodule.subset_span (Or.inl hf))
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
      rw [← hr, ← hB]
      exact Submodule.smul_mem _ r (Submodule.subset_span hgB)

theorem mulIdeal_eq_span_mul_span (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  show ((Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} : Submodule R K) : Set K) = _
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem addIdeal_eq_powIdeal_of_powIdeal_le {π σ a : IdealSheaf k K} {R : Subalgebra k K} {N c : ℕ} (haR : a R ⊆ R)
    (hσπ : powIdeal σ N R ⊆ π R) :
    addIdeal (powIdeal π c) (mulIdeal a (powIdeal σ (c * N))) R = powIdeal π c R := by
  apply spanIn_union_eq_left_of_subset (spanIn_powIdeal c)
  rw [mulIdeal_eq_span_mul_span]
  have h1 : Submodule.span R (a R) ≤ 1 := span_le_one_of_subset haR
  have h2 : Submodule.span R ((Submodule.span R (σ R) ^ (c * N) : Submodule R K) : Set K) ≤
      Submodule.span R (π R) ^ c := by
    rw [Submodule.span_eq, mul_comm c N, pow_mul]
    apply pow_le_pow_left
    have : Submodule.span R (σ R) ^ N ≤ Submodule.span R (π R) := by
      intro x hx
      have hx' : x ∈ π R := hσπ hx
      exact Submodule.subset_span hx'
    exact this
  have : Submodule.span R (a R) * Submodule.span R ((Submodule.span R (σ R) ^ (c * N) : Submodule R K) : Set K) ≤
      Submodule.span R (π R) ^ c := by
    calc _ ≤ 1 * Submodule.span R (π R) ^ c := mul_le_mul' h1 h2
      _ = _ := one_mul _
  exact this

theorem addIdeal_eq_mulIdeal_of_le_powIdeal {π σ a : IdealSheaf k K} {R : Subalgebra k K} {N M₀ : ℕ} (hσR : σ R ⊆ R)
    (hπσ : π R ⊆ powIdeal σ (2 * N) R) (hM : powIdeal π M₀ R ⊆ a R) :
    addIdeal (powIdeal π (2 * M₀ + 1)) (mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N))) R =
      mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)) R := by
  apply spanIn_union_eq_right_of_subset (spanIn_spanIn _)
  show powIdeal π (2 * M₀ + 1) R ⊆ mulIdeal a (powIdeal σ ((2 * M₀ + 1) * N)) R
  rw [mulIdeal_eq_span_mul_span]
  show ((Submodule.span R (π R) ^ (2 * M₀ + 1) : Submodule R K) : Set K) ⊆ _
  apply SetLike.coe_subset_coe.2
  rw [show 2 * M₀ + 1 = M₀ + (M₀ + 1) by omega, pow_add]
  show _ ≤ Submodule.span R (a R) *
    Submodule.span R ((Submodule.span R (σ R) ^ ((M₀ + (M₀ + 1)) * N) : Submodule R K) : Set K)
  rw [Submodule.span_eq]
  apply mul_le_mul'
  · intro x hx
    exact Submodule.subset_span (hM hx)
  · have hP : Submodule.span R (π R) ≤ Submodule.span R (σ R) ^ (2 * N) := by
      rw [Submodule.span_le]; exact hπσ
    calc Submodule.span R (π R) ^ (M₀ + 1) ≤ (Submodule.span R (σ R) ^ (2 * N)) ^ (M₀ + 1) := pow_le_pow_left hP _
      _ = Submodule.span R (σ R) ^ (2 * N * (M₀ + 1)) := (pow_mul _ _ _).symm
      _ ≤ Submodule.span R (σ R) ^ ((M₀ + (M₀ + 1)) * N) :=
          pow_le_pow_right_of_le_one' (span_le_one_of_subset hσR) (by
            have : (M₀ + (M₀ + 1)) * N ≤ 2 * N * (M₀ + 1) := by
              rw [show M₀ + (M₀ + 1) = 2 * M₀ + 1 by omega]; nlinarith
            exact this)

theorem monomials_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : monomials π R = monomials π' R := by
  unfold monomials; rw [h]

theorem mul_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ⟨(hm.2.2 hf).1, ?_⟩⟩
  obtain ⟨-, i, hi⟩ := hm.2.2 hf
  obtain ⟨-, j, hj⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hi
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 hj
  refine ⟨i + j, Submodule.mem_span_singleton.2 ⟨r * r', ?_⟩⟩
  have hr1 : (r : K) * m = f ^ i := hr
  have hr2 : (r' : K) * m' = f ^ j := hr'
  show ((r : K) * r') * (m * m') = f ^ (i + j)
  rw [pow_add, ← hr1, ← hr2]; ring

theorem integralClosureIdeal_span_union_mul_eq_of_monomial (hIc : IntegralClosureProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} {P C a : Set K} {m₁ m₂ : K}
    (hP : P = spanIn R {m₁}) (hC : C = spanIn R {m₂})
    (hmono : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R a = spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R a ∩ monomials π R)) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R (P ∪ spanIn R {f | ∃ x ∈ a, ∃ y ∈ C, f = x * y})) =
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ({m₁} ∪ (fun t => m₂ * t) '' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R a ∩ monomials π R)) := by
  set T0 := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R a ∩ monomials π R with hT0
  set T := {m₁} ∪ (fun t => m₂ * t) '' T0 with hT
  set I0 := spanIn R (P ∪ spanIn R {f | ∃ x ∈ a, ∃ y ∈ C, f = x * y}) with hI0
  have hTicl : spanIn R T ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T := hIc.span.2.2.1
  have hsT : spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T := hIc.span.1
  have hmul : ∀ x ∈ Submodule.span R T0, m₂ * x ∈ Submodule.span R ((fun t => m₂ * t) '' T0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
        have e : m₂ * (r • x) = r • (m₂ * x) := by
          show m₂ * ((r : K) * x) = (r : K) * (m₂ * x); ring
        rw [e]; exact Submodule.smul_mem _ r hx
  have h1 : I0 ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T := by
    rw [hI0, ← hsT]
    apply Submodule.span_mono
    rintro f (hf | hf)
    · rw [hP] at hf
      apply hTicl
      exact Submodule.span_mono (Set.subset_union_left) hf
    · rw [← hsT]
      refine Submodule.span_le.2 ?_ hf
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hC] at hy
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hy
      have hxa : x ∈ Submodule.span R T0 := by
        have : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R a := hIc.span.2.2.1 (Submodule.subset_span hx)
        rw [hmono] at this; exact this
      have hm := hmul x hxa
      have e : x * y = r • (m₂ * x) := by
        rw [← hr]; show x * ((r : K) * m₂) = (r : K) * (m₂ * x); ring
      rw [e]
      exact Submodule.subset_span (hTicl (Submodule.smul_mem _ r (Submodule.span_mono Set.subset_union_right hm)))
  have hI0icl : I0 ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I0 := fun f hf => hIc.span.2.2.1 (Submodule.subset_span hf)
  have h2 : T ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I0 := by
    rintro f (hf | ⟨t, ⟨ht, -⟩, rfl⟩)
    · rw [Set.mem_singleton_iff] at hf; subst hf
      apply hI0icl
      apply Submodule.subset_span
      left; rw [hP]; exact Submodule.subset_span rfl
    · have hm₂ : m₂ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {m₂} := hIc.span.2.2.1 (Submodule.subset_span rfl)
      have := hIc.mul hm₂ ht
      refine hIc.mono le_rfl ?_ this
      rw [Submodule.span_mul_span]
      intro g hg
      apply hIc.span.2.2.1
      refine Submodule.span_mono ?_ hg
      rintro _ ⟨u, hu, x, hx, rfl⟩
      rw [Set.mem_singleton_iff] at hu; rw [hu]
      show m₂ * x ∈ I0
      apply Submodule.subset_span
      right
      apply Submodule.subset_span
      refine ⟨x, hx, m₂, ?_, mul_comm _ _⟩
      rw [hC]; exact Submodule.subset_span rfl
  apply Set.Subset.antisymm
  · exact hIc.mono le_rfl h1
  · exact hIc.mono le_rfl h2

theorem insert_image_mul_subset_monomials {π : IdealSheaf k K} {R : Subalgebra k K} {a : Set K} {m₁ m₂ : K} (h1 : m₁ ∈ monomials π R)
    (h2 : m₂ ∈ monomials π R) : {m₁} ∪ (fun t => m₂ * t) '' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R a ∩ monomials π R) ⊆ monomials π R := by
  rintro f (hf | ⟨t, ⟨-, ht⟩, rfl⟩)
  · rw [Set.mem_singleton_iff] at hf; subst hf; exact h1
  · exact mul_mem_monomials h2 ht

theorem isPrincipalAt_congr {J J' : IdealSheaf k K} {R : Subalgebra k K} (h : J R = J' R) : IsPrincipalAt J R ↔ IsPrincipalAt J' R := by
  unfold IsPrincipalAt; rw [h]

theorem isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : IsLogRegular π R ↔ IsLogRegular π' R := by
  unfold IsLogRegular; rw [h]

end IdealOperations
end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
