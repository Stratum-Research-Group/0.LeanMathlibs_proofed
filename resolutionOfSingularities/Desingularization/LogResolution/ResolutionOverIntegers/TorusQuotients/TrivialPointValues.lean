import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealIntegralClosureComap
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_spanIn_singleton {R : Subalgebra k K} {a x : K} : x ∈ spanIn R {a} ↔ ∃ c ∈ R, x = c * a := by
  show x ∈ Submodule.span R {a} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem algebraMap_mem_spanIn_pow_of_mem_span_pow {R₀ : Subalgebra k K} {Q : Subalgebra k K'} (hle : ∀ c ∈ R₀, algebraMap K K' c ∈ Q)
    {S : Set K} {g : K'} (hS : ∀ s ∈ S, algebraMap K K' s ∈ spanIn Q {g}) (n : ℕ) {x : K}
    (hx : x ∈ ((Submodule.span R₀ S) ^ n : Submodule R₀ K)) : algebraMap K K' x ∈ spanIn Q {g ^ n} := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    rw [pow_zero, mem_spanIn_singleton]
    exact ⟨_, hle _ y.2, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz => ?_) (fun y z hy hz => ?_)
    · obtain ⟨c, hc, e⟩ := mem_spanIn_singleton.1 (ih hy)
      have hz' : algebraMap K K' z ∈ spanIn Q {g} := by
        have h1 := CubeExtension.algebraMap_mem_spanIn_image hle (S := S) (x := z) hz
        have h2 : Submodule.span Q (algebraMap K K' '' S) ≤ Submodule.span Q {g} := by
          rw [Submodule.span_le]
          rintro _ ⟨s, hs, rfl⟩
          exact hS s hs
        exact h2 h1
      obtain ⟨c', hc', e'⟩ := mem_spanIn_singleton.1 hz'
      rw [mem_spanIn_singleton]
      refine ⟨c * c', mul_mem hc hc', ?_⟩
      rw [map_mul, e, e', pow_succ]
      ring
    · rw [map_add]
      exact Submodule.add_mem _ hy hz

theorem mul_mem_spanIn_image {Q : Subalgebra k K'} {S₁ S₂ S₃ : Set K} (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a * b ∈ S₃) {x y : K'}
    (hx : x ∈ spanIn Q (algebraMap K K' '' S₁)) (hy : y ∈ spanIn Q (algebraMap K K' '' S₂)) :
    x * y ∈ spanIn Q (algebraMap K K' '' S₃) := by
  have hxy : x * y ∈ Submodule.span Q (algebraMap K K' '' S₁) * Submodule.span Q (algebraMap K K' '' S₂) :=
    Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at hxy
  refine Submodule.span_mono ?_ hxy
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, h a ha b hb, map_mul _ _ _⟩

theorem pow_mem_spanIn_image_span_pow {R₀ : Subalgebra k K} {Q : Subalgebra k K'} {S : Set K} {g : K'}
    (hg : g ∈ spanIn Q (algebraMap K K' '' S)) (n : ℕ) :
    g ^ n ∈ spanIn Q (algebraMap K K' '' (((Submodule.span R₀ S) ^ n : Submodule R₀ K) : Set K)) := by
  induction n with
  | zero =>
    rw [pow_zero g]
    apply Submodule.subset_span
    refine ⟨1, ?_, map_one _⟩
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | succ n ih =>
    rw [pow_succ g n]
    refine mul_mem_spanIn_image (S₂ := S) (fun a ha b hb => ?_) ih hg
    show a * b ∈ ((Submodule.span R₀ S) ^ (n + 1) : Submodule R₀ K)
    rw [pow_succ]
    exact Submodule.mul_mem_mul ha (Submodule.subset_span hb)
end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem pow_mul_prod_toNat_eq_of_div_pow_eq {ι : Type*} (s : Finset ι) {α β γ : ℝ} (t : ι → ℝ) (b : ι → ℤ) (a d : ℕ) (hβ : β ≠ 0)
    (ht : ∀ i, t i ≠ 0) (h : (α / β) ^ d = γ ^ a * ∏ i ∈ s, t i ^ b i) :
    α ^ d * ∏ i ∈ s, t i ^ (-b i).toNat = β ^ d * γ ^ a * ∏ i ∈ s, t i ^ (b i).toNat := by
  have hz : ∀ i, t i ^ b i = t i ^ (b i).toNat / t i ^ (-b i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (ht i), Int.toNat_sub_toNat_neg]
  rw [Finset.prod_congr rfl (fun i _ => hz i), Finset.prod_div_distrib, div_pow] at h
  have hn : ∏ i ∈ s, t i ^ (-b i).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht i)
  have hβd : β ^ d ≠ 0 := pow_ne_zero _ hβ
  rw [div_eq_iff hβd] at h
  rw [h]
  field_simp

theorem toFun_mul_of_point_eq_top (w : LocalSeminorm k L) (hw : w.R = ⊤) (x y : L) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem toFun_pow_of_point_eq_top (w : LocalSeminorm k L) (hw : w.R = ⊤) (x : L) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, toFun_mul_of_point_eq_top w hw, ih, pow_succ]

theorem toFun_prod_of_point_eq_top {ι : Type*} (w : LocalSeminorm k L) (hw : w.R = ⊤) (s : Finset ι) (f : ι → L) :
    w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, toFun_mul_of_point_eq_top w hw, ih]

theorem toFun_ne_zero_of_point_eq_top (w : LocalSeminorm k L) (hw : w.R = ⊤) {x : L} (hx : x ≠ 0) : w.v x ≠ 0 := by
  have hm : x ∈ w.R := by rw [hw]; trivial
  intro h0
  apply (w.supp x hm).1 h0
  refine ⟨hm, hx, ?_⟩
  rw [hw]
  trivial

theorem exists_isUnitIn_eq_mul_of_toFun_eq (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVT : ValuativeCriterion k) (hIc : IntegralClosureProperties k) [FaithfulSMul k L] {Q : Subalgebra k L}
    (hQ : IsChartPoint Q) {a b : L} (hb0 : b ≠ 0) (ha0 : a ≠ 0)
    (h : ∀ w : LocalSeminorm k L, w.R = ⊤ → w.IsCentredAt Q → w.v a = w.v b) : ∃ ε, IsUnitIn Q ε ∧ a = ε * b := by
  have hN : IsNormal Q := (hB.pt hQ).2.1
  have h1 : a ∈ idealIntegralClosure Q {b} := (hVT.test hQ (Set.finite_singleton b) ⟨b, rfl, hb0⟩).2
    fun w hw hc => ⟨b, rfl, (h w hw hc).le⟩
  have h2 : b ∈ idealIntegralClosure Q {a} := (hVT.test hQ (Set.finite_singleton a) ⟨a, rfl, ha0⟩).2
    fun w hw hc => ⟨a, rfl, (h w hw hc).ge⟩
  rw [hIc.princ hN] at h1 h2
  have e1 := RadiusTorsor.div_mem_of_mem_spanIn hb0 h1
  have e2 := RadiusTorsor.div_mem_of_mem_spanIn ha0 h2
  refine ⟨a / b, ⟨e1, div_ne_zero ha0 hb0, by rw [inv_div]; exact e2⟩, (div_mul_cancel₀ a hb0).symm⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
