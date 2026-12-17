import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartExistence

theorem mem_pow_smul_top_iff {S : Type*} [CommRing S] (J : Ideal S) (n : ℕ) (x : S) :
    x ∈ (J ^ n • ⊤ : Submodule S S) ↔ x ∈ J ^ n := by
  change x ∈ (J ^ n • ⊤ : Ideal S) ↔ _
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem surjective_of_surjective_mod_span {S D : Type*} [CommRing S] [CommRing D] (φ : S →+* D) (J : Ideal S) [hP : IsPrecomplete J S]
    (x : S) (hx : x ∈ J) (hJ : J.map φ ≤ Ideal.span {φ x}) [hH : IsHausdorff (Ideal.span {φ x}) D]
    (hmod : ∀ d : D, ∃ s : S, ∃ e : D, d = φ s + φ x * e) : Function.Surjective φ := by
  intro d
  choose sf ef hse using hmod
  let dd : ℕ → D := fun n => Nat.rec d (fun _ dn => ef dn) n
  let σ : ℕ → S := fun n => ∑ i ∈ Finset.range n, x ^ i * sf (dd i)
  have key : ∀ n, d = φ (σ n) + φ x ^ n * dd n := by
    intro n
    induction n with
    | zero => simp [σ, dd]
    | succ n ih =>
      have h1 := hse (dd n)
      have e1 : dd (n + 1) = ef (dd n) := rfl
      have e2 : σ (n + 1) = σ n + x ^ n * sf (dd n) := Finset.sum_range_succ _ _
      rw [e2, e1, map_add, map_mul, map_pow]
      calc d = φ (σ n) + φ x ^ n * dd n := ih
        _ = _ := by linear_combination (φ x ^ n) * h1
  have hmemJ : ∀ m i, m ≤ i → ∀ s : S, x ^ i * s ∈ J ^ m := fun m i hmi s =>
    Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hmi (Ideal.pow_mem_pow hx i))
  obtain ⟨L, hL⟩ := hP.prec (f := σ) (fun {m n} hmn => by
    rw [SModEq.sub_mem, mem_pow_smul_top_iff]
    have : σ m - σ n = -∑ i ∈ Finset.Ico m n, x ^ i * sf (dd i) := by
      simp only [σ]; rw [← Finset.sum_range_add_sum_Ico _ hmn]; ring
    rw [this]
    exact neg_mem (Ideal.sum_mem _ fun i hi => hmemJ m i (Finset.mem_Ico.mp hi).1 _))
  refine ⟨L, ?_⟩
  rw [← sub_eq_zero]
  refine hH.haus _ fun n => ?_
  rw [SModEq.zero, mem_pow_smul_top_iff]
  have h2 : L - σ n ∈ J ^ n := by
    have := (hL n).symm
    rwa [SModEq.sub_mem, mem_pow_smul_top_iff] at this
  have h3 : φ (L - σ n) ∈ Ideal.span {φ x} ^ n := by
    have : (J ^ n).map φ ≤ Ideal.span {φ x} ^ n := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hJ n
    exact this (Ideal.mem_map_of_mem φ h2)
  have h4 : φ x ^ n * dd n ∈ Ideal.span {φ x} ^ n := by
    rw [Ideal.span_singleton_pow]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : φ L - d = φ (L - σ n) - φ x ^ n * dd n := by
    rw [map_sub]; linear_combination -(key n)
  rw [this]; exact sub_mem h3 h4

theorem injective_of_injective_mod_span {M D : Type*} [CommRing M] [CommRing D] (ψ : M →+* D) (t : M) [hH : IsHausdorff (Ideal.span {t}) M]
    (hmod : ∀ m, ψ m ∈ Ideal.span {ψ t} → m ∈ Ideal.span {t}) (htf : ∀ d, ψ t * d = 0 → d = 0) :
    Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  have step : ∀ n : ℕ, ∃ m', m = t ^ n * m' ∧ ψ m' = 0 := by
    intro n
    induction n with
    | zero => exact ⟨m, by simp, hm⟩
    | succ n ih =>
      obtain ⟨m', h1, h2⟩ := ih
      obtain ⟨m'', h3⟩ := Ideal.mem_span_singleton'.mp (hmod m' (by rw [h2]; exact zero_mem _))
      refine ⟨m'', by rw [h1, ← h3]; ring, htf _ ?_⟩
      have := h2
      rw [← h3, map_mul, mul_comm] at this
      exact this
  refine hH.haus m fun n => ?_
  obtain ⟨m', h1, -⟩ := step n
  rw [SModEq.zero, mem_pow_smul_top_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨m', by rw [h1, mul_comm]⟩

end ToricChartExistence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
