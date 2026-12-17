import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSeriesDerivation
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate

universe u

section

variable {R L : Type*} [CommRing R] [Field L]

open Finset

theorem apply_pow_succ_of_leibniz (Ψ : R →+* L) (Δ : R → L)
    (hmul : ∀ a b, Δ (a * b) = Ψ a * Δ b + Ψ b * Δ a) (c : R) (n : ℕ) :
    Δ (c ^ (n + 1)) = ((n : L) + 1) * Ψ c ^ n * Δ c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hmul, ih, map_pow]
    push_cast
    ring

theorem derivation_eq_zero_of_vanishing_on_generators (p : ℕ) [Fact p.Prime] [CharP L p] (Ψ : R →+* L) (S : Set R) (hS : ∀ s ∈ S, Ψ s = 0)
    {c d : ℕ} (y : Fin c → R) (W : Fin d → R) (hy : ∀ j, Ψ (y j) = 0)
    (hgen : ∀ f : R, ∃ a : (Fin d → Fin p) → R,
      f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * a β ^ p ∈ Ideal.span (S ∪ Set.range y))
    (Δ : R → L) (hA : ∀ a b, Δ (a + b) = Δ a + Δ b) (hM : ∀ a b, Δ (a * b) = Ψ a * Δ b + Ψ b * Δ a)
    (hK : ∀ s ∈ S, Δ s = 0) (hDy : ∀ j, Δ (y j) = 0) (hDW : ∀ i, Δ (W i) = 0) : Δ = 0 := by
  classical
  have h0 : Δ 0 = 0 := by have := hA 0 0; simp at this; exact this
  have h1 : Δ 1 = 0 := by
    have := hM 1 1; rw [one_mul, map_one, one_mul] at this; linear_combination -this
  have hp : ∀ x : R, Δ (x ^ p) = 0 := fun x => by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
    have hc : ((m : L) + 1) = 0 := by
      have := CharP.cast_eq_zero L p; rw [hm] at this; push_cast at this; exact this
    rw [hm, apply_pow_succ_of_leibniz Ψ Δ hM, hc]; ring
  have hWpow : ∀ i (n : ℕ), Δ (W i ^ n) = 0 := fun i n => by
    cases n with
    | zero => simpa using h1
    | succ n => rw [apply_pow_succ_of_leibniz Ψ Δ hM, hDW]; ring
  have hprod : ∀ β : Fin d → Fin p, Δ (∏ i, W i ^ (β i : ℕ)) = 0 := fun β => by
    refine Finset.prod_induction _ (fun x => Δ x = 0) (fun a b ha hb => ?_) h1 (fun i _ => hWpow i _)
    rw [hM, ha, hb]; ring
  have hsum : ∀ a : (Fin d → Fin p) → R, Δ (∑ β, (∏ i, W i ^ (β i : ℕ)) * a β ^ p) = 0 := fun a => by
    refine Finset.sum_induction _ (fun x => Δ x = 0) (fun u v hu hv => ?_) h0 (fun β _ => ?_)
    · rw [hA, hu, hv, add_zero]
    · rw [hM, hprod, hp]; ring
  have hI : ∀ x ∈ Ideal.span (S ∪ Set.range y), Ψ x = 0 ∧ Δ x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | ⟨j, rfl⟩
      · exact ⟨hS x hx, hK x hx⟩
      · exact ⟨hy j, hDy j⟩
    | zero => exact ⟨map_zero Ψ, h0⟩
    | add u v _ _ hu hv => exact ⟨by rw [map_add, hu.1, hv.1, add_zero], by rw [hA, hu.2, hv.2, add_zero]⟩
    | smul r u _ hu =>
      refine ⟨by rw [smul_eq_mul, map_mul, hu.1, mul_zero], ?_⟩
      rw [smul_eq_mul, hM, hu.1, hu.2]; ring
  funext f
  obtain ⟨a, ha⟩ := hgen f
  have e : f = (f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * a β ^ p) + ∑ β, (∏ i, W i ^ (β i : ℕ)) * a β ^ p := by ring
  rw [Pi.zero_apply, e, hA, (hI _ ha).2, hsum, add_zero]

theorem card_independent_derivations_le (p : ℕ) [Fact p.Prime] [CharP L p] (Ψ : R →+* L) (S : Set R) (hS : ∀ s ∈ S, Ψ s = 0)
    {c d N : ℕ} (y : Fin c → R) (W : Fin d → R) (hy : ∀ j, Ψ (y j) = 0)
    (hgen : ∀ f : R, ∃ a : (Fin d → Fin p) → R,
      f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * a β ^ p ∈ Ideal.span (S ∪ Set.range y))
    (D : Fin N → R → L)
    (hadd : ∀ j a b, D j (a + b) = D j a + D j b)
    (hmul : ∀ j a b, D j (a * b) = Ψ a * D j b + Ψ b * D j a)
    (hkill : ∀ j, ∀ s ∈ S, D j s = 0)
    (hind : ∀ g : Fin N → L, (∀ f, ∑ j, g j * D j f = 0) → g = 0) :
    N ≤ c + d := by
  classical
  let P : (R → L) → Prop := fun Δ => (∀ a b, Δ (a + b) = Δ a + Δ b) ∧
    (∀ a b, Δ (a * b) = Ψ a * Δ b + Ψ b * Δ a) ∧ ∀ s ∈ S, Δ s = 0
  have hzero : ∀ Δ, P Δ → (∀ j, Δ (y j) = 0) → (∀ i, Δ (W i) = 0) → Δ = 0 :=
    fun Δ ⟨hA, hM, hK⟩ hDy hDW => derivation_eq_zero_of_vanishing_on_generators p Ψ S hS y W hy hgen Δ hA hM hK hDy hDW
  have hspan : ∀ Δ ∈ Submodule.span L (Set.range D), P Δ := by
    intro Δ hΔ
    induction hΔ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨hadd j, hmul j, hkill j⟩
    | zero => exact ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => rfl⟩
    | add u v _ _ hu hv =>
      refine ⟨fun a b => ?_, fun a b => ?_, fun s hs => ?_⟩
      · simp only [Pi.add_apply, hu.1, hv.1]; ring
      · simp only [Pi.add_apply, hu.2.1, hv.2.1]; ring
      · simp only [Pi.add_apply, hu.2.2 s hs, hv.2.2 s hs, add_zero]
    | smul r u _ hu =>
      refine ⟨fun a b => ?_, fun a b => ?_, fun s hs => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, hu.1]; ring
      · simp only [Pi.smul_apply, smul_eq_mul, hu.2.1]; ring
      · simp only [Pi.smul_apply, smul_eq_mul, hu.2.2 s hs, mul_zero]
  let ev : (R → L) →ₗ[L] (Fin c ⊕ Fin d → L) :=
    LinearMap.pi (fun o => LinearMap.proj (R := L) (φ := fun _ : R => L) (Sum.elim y W o))
  have hli : LinearIndependent L D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := hind g (fun f => by
      have := congrFun hg f
      simpa [Finset.sum_apply, smul_eq_mul] using this)
    intro i; rw [this]; rfl
  have hli2 : LinearIndependent L (ev ∘ D) := by
    refine hli.map ?_
    rw [Submodule.disjoint_def]
    intro Δ hΔ hker
    rw [LinearMap.mem_ker] at hker
    refine hzero Δ (hspan Δ hΔ) (fun j => ?_) (fun i => ?_)
    · have := congrFun hker (Sum.inl j); simpa [ev] using this
    · have := congrFun hker (Sum.inr i); simpa [ev] using this
  have := hli2.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] using this

end

theorem exists_ne_zero_sum_mul_constantCoeff_eq_zero {σ : Type} [DecidableEq σ] {κ : Type u} [Field κ] {N : ℕ} {ι : Type*}
    (μ : Fin N → MvPowerSeries σ κ) (hμ : μ ≠ 0) (F : Fin N → ι → MvPowerSeries σ κ)
    (hF : ∀ f, ∑ j, μ j * F j f = 0) :
    ∃ a : Fin N → κ, a ≠ 0 ∧ ∀ f, ∑ j, a j * coeff 0 (F j f) = 0 := by
  classical
  have hex : ∃ n, ∃ α : σ →₀ ℕ, α.degree = n ∧ ∃ j, coeff α (μ j) ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, μ j ≠ 0 := by
      by_contra h; push Not at h; exact hμ (funext h)
    obtain ⟨α, hα⟩ : ∃ α, coeff α (μ j) ≠ 0 := by
      by_contra h; push Not at h; exact hj (MvPowerSeries.ext fun α => by simpa using h α)
    exact ⟨_, α, rfl, j, hα⟩
  obtain ⟨α, hαd, j0, hj0⟩ := Nat.find_spec hex
  have hmin : ∀ β : σ →₀ ℕ, β.degree < Nat.find hex → ∀ j, coeff β (μ j) = 0 := by
    intro β hβ j
    by_contra h
    exact Nat.find_min hex hβ ⟨β, rfl, j, h⟩
  refine ⟨fun j => coeff α (μ j), fun h => hj0 (congrFun h j0), fun f => ?_⟩
  have h0 := congrArg (coeff α) (hF f)
  rw [map_sum, map_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul, Finset.sum_eq_single (α, 0)]
  · intro p hp hne
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 : p.2 ≠ 0 := by
      intro h2; apply hne
      exact Prod.ext (by rw [← hp', h2, add_zero]) h2
    have hd : p.1.degree < Nat.find hex := by
      have h3 : p.1.degree + p.2.degree = α.degree := by rw [← map_add, hp']
      have : p.2.degree ≠ 0 := fun h => h2 ((Finsupp.degree_eq_zero_iff _).mp h)
      omega
    rw [hmin _ hd j, zero_mul]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
