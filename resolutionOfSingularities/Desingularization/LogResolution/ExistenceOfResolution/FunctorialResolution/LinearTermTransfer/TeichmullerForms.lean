import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.ChainRule
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.LinearTerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.TeichmullerForms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.prod_teichmuller_mul_unit {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → WittVector p O)
    (hf : ∀ m ∈ s, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ f m = WittVector.teichmuller p c * w) :
    ∃ (c : O) (w : WittVector p O), IsUnit w ∧ ∏ m ∈ s, f m = WittVector.teichmuller p c * w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, isUnit_one, by rw [Finset.prod_empty, map_one, mul_one]⟩
  | insert a s ha ih =>
    obtain ⟨c, w, hw, h⟩ := ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
    obtain ⟨c₁, w₁, hw₁, h₁⟩ := hf a (Finset.mem_insert_self a s)
    refine ⟨c₁ * c, w₁ * w, hw₁.mul hw, ?_⟩
    rw [Finset.prod_insert ha, h, h₁, map_mul]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_teichmuller_mul_unit_of_coordinate (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n₂ n'' : ℕ} {S₂ S'' : Type u} [CommRing S₂] [CommRing S'']
    {C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₂ S₂} {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n'' S''} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₂ C'') (j'' : S'' →+* WittVector p O)
    (τ'' : Fin n'' → O)
    (hL'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C'' j'' τ'') (l : Fin n₂) (hl : l ∈ C₂.xs) :
    ∃ (c : O) (w : WittVector p O), IsUnit w ∧
      j'' (Φ.Φ (C₂.coord l)) = WittVector.teichmuller p c * w := by
  classical
  rw [Φ.hx l hl, map_mul, map_prod]
  obtain ⟨c, w, hw, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.prod_teichmuller_mul_unit Finset.univ (fun m => j'' (C''.coord m ^ Φ.a l m)) (fun m _ => by
    by_cases hm : m ∈ C''.xs
    · obtain ⟨w, hw, h⟩ := hL''.1 m hm
      exact ⟨τ'' m ^ Φ.a l m, w ^ Φ.a l m, hw.pow _, by rw [map_pow, h, mul_pow, map_pow]⟩
    · exact ⟨1, 1, isUnit_one, by rw [Φ.a_zero l m hm, pow_zero, map_one, map_one, mul_one]⟩)
  refine ⟨c, w * j'' (Φ.u l), hw.mul ((Φ.u_unit l).map j''), ?_⟩
  rw [h]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.exists_sub_eq_mul_of_teichmuller_form (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {n₂ : ℕ} {S₂ : Type u}
    [CommRing S₂]
    (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₂ S₂) (j₂ ι : S₂ →+* WittVector p O) (τ₂ : Fin n₂ → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C₂ j₂ τ₂)
    (l : Fin n₂)
    (hl : l ∈ C₂.xs)
    (hform : ∃ (c : O) (w : WittVector p O), IsUnit w ∧
      ι (C₂.coord l) = WittVector.teichmuller p c * w)
    (hcong : ι (C₂.coord l) - j₂ (C₂.coord l) ∈ Ideal.span {ξ}) :
    ∃ ε : WittVector p O, ι (C₂.coord l) - j₂ (C₂.coord l) = ξ * (j₂ (C₂.coord l) * ε) := by
  obtain ⟨hTm, hmul, -, -, hzero, -, hcongN, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  obtain ⟨w₂, hw₂, hj₂⟩ := hL.1 l hl
  obtain ⟨c, w, hw, hι⟩ := hform
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (WittVector.teichmuller p (τ₂ l) * w₂) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (WittVector.teichmuller p c * w) := by
    rw [← hj₂, ← hι]; exact (hcongN _ _ hcong).symm
  obtain ⟨U, -, hUe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.exists_unit_teichmuller_of_untiltNorm_eq Vp hξ hw₂ hw hN
  have hmem : j₂ (C₂.coord l) * (U - 1) ∈ Ideal.span {ξ} := by
    have : j₂ (C₂.coord l) * (U - 1) = ι (C₂.coord l) - j₂ (C₂.coord l) := by rw [hι, hUe, hj₂]; ring
    rw [this]; exact hcong
  have h0 := (hzero _).2 hmem
  have hj₂N : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j₂ (C₂.coord l)) = Vp.v (τ₂ l) := by
    rw [hj₂, hmul, hTm, hunit w₂ hw₂, mul_one]
  rw [hmul, hj₂N] at h0
  have hτ : Vp.v (τ₂ l) ≠ 0 := by
    intro h
    have h' := Vp.eq_zero _ h
    apply hL.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [h']
    exact zero_pow (by have := C₂.α_pos l hl; omega)
  have hU1 := (hzero _).1 ((mul_eq_zero.mp h0).resolve_left hτ)
  obtain ⟨ε, hε⟩ := Ideal.mem_span_singleton'.mp hU1
  refine ⟨ε, ?_⟩
  rw [hι, hUe, ← hj₂]
  linear_combination (-(j₂ (C₂.coord l))) * hε

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.difference_sub_linearTerm_mem_span {n₂ : ℕ} {S₂ : Type u} [CommRing S₂] [IsDomain (WittVector p O)] (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₂ S₂)
    (j₂ ι : S₂ →+* WittVector p O) {ξ : WittVector p O}
    (hξ0 : ξ ≠ 0) (δ : S₂ → WittVector p O) (hδ : ∀ s, ι s - j₂ s = ξ * δ s)
    (Jg₂ : S₂ →+* MvPowerSeries (Fin n₂) (WittVector p O))
    (hJ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₂ j₂ Jg₂) (ε : Fin n₂ → WittVector p O) (hε : ∀ l, δ (C₂.coord l) = j₂ (C₂.logCoordOrOne l) * ε l)
    (s : S₂) :
    δ s - ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ s l * ε l ∈ Ideal.span {ξ} := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {ξ})
  have hq : ∀ s, q (ι s) = q (j₂ s) := fun s => Ideal.Quotient.eq.mpr (by
    rw [hδ s]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have hadd : ∀ x y, δ (x + y) = δ x + δ y := fun x y => by
    apply mul_left_cancel₀ hξ0
    rw [← hδ, mul_add, ← hδ, ← hδ, map_add, map_add]; ring
  have hmul : ∀ x y, δ (x * y) = ι x * δ y + j₂ y * δ x := fun x y => by
    apply mul_left_cancel₀ hξ0
    have e1 := hδ x; have e2 := hδ y
    rw [← hδ, map_mul, map_mul]
    linear_combination (ι x) * e2 + (j₂ y) * e1
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.derivation_ext_of_coordinates C₂ (q.comp j₂) (fun s => q (δ s)) (fun s => q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ s l * ε l))
    (fun x y => by simp only [hadd, map_add])
    (fun x y => by simp only [hmul, map_add, map_mul, hq, RingHom.comp_apply])
    (fun x y => by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add, add_mul, Finset.sum_add_distrib, map_add])
    (fun x y => by
      simp only [RingHom.comp_apply]
      have : ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (x * y) l * ε l =
          j₂ x * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ y l * ε l + j₂ y * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l * ε l := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ₂.1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, map_add, map_mul, map_mul])
    (fun k => by
      have hsum : ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (C₂.coord k) l * ε l = j₂ (C₂.logCoordOrOne k) * ε k := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_coordinate hJ₂]
        rw [Finset.sum_eq_single k (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul]) (by simp),
          if_pos rfl]
      change q (δ (C₂.coord k)) = q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (C₂.coord k) l * ε l)
      rw [hsum, hε]) s
  exact Ideal.Quotient.eq.mp key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.TeichmullerForms
