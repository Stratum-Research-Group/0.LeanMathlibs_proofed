import Desingularization.FunctorialResolution.GoodSetups.SmoothnessCondition
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.BaseChange
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.CentreCharts
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.Ratios
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.TraceRadicals
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.IdealsUnderFlatMaps
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.SmoothBaseChange
open scoped nonZeroDivisors

universe u

section

private lemma map_finset_inf_of_flat {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) (hψ : ψ.Flat) {ι : Type*}
    (K : ι → Ideal A) (s : Finset ι) : (s.inf K).map ψ = s.inf fun i => (K i).map ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, Ideal.map_top]
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_inf_of_flat ψ hψ, ih]

private lemma map_iInf_fin_of_flat {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) (hψ : ψ.Flat) {n : ℕ}
    (K : Fin n → Ideal A) : (⨅ i, K i).map ψ = ⨅ i, (K i).map ψ := by
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf, map_finset_inf_of_flat ψ hψ]

private lemma traceCenterIdeal_eq_iInf_generators {R : Type u} [CommRing R] (𝔞 IS I : Ideal R) {r : ℕ} (ID : Fin r → Ideal R) (m : ℕ) {n : ℕ}
    (c : Fin n → R) (hc : Ideal.span (Set.range c) = 𝔞) (hI : I.FG ∧ (I = ⊥ ∨ ∃ x ∈ I, x ∈ R⁰))
    (hID : ∀ D, (ID D).FG ∧ (ID D = ⊥ ∨ ∃ x ∈ ID D, x ∈ R⁰)) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m = ⨅ i, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal 𝔞 IS I ID m (c i) := by
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterIdeal_eq_iInf]
  apply le_antisymm
  · exact le_iInf fun i => iInf₂_le (c i) (hc ▸ Ideal.subset_span ⟨i, rfl⟩)
  · exact le_iInf₂ fun g hg => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.iInf_traceCenterChart_le 𝔞 IS I ID m c hc hI hID hg

private lemma fg_and_bot_or_exists_nonZeroDivisor {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] (X : Ideal A) :
    X.FG ∧ (X = ⊥ ∨ ∃ x ∈ X, x ∈ A⁰) := by
  refine ⟨IsNoetherian.noetherian X, ?_⟩
  by_cases h : X = ⊥
  · exact Or.inl h
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact Or.inr ⟨x, hx, mem_nonZeroDivisors_of_ne_zero hx0⟩

private lemma fg_and_regular_map_of_flat {A B : Type u} [CommRing A] [CommRing B] (ψ : A →+* B) (hψ : ψ.Flat) {X : Ideal A}
    (h : X.FG ∧ (X = ⊥ ∨ ∃ x ∈ X, x ∈ A⁰)) : (X.map ψ).FG ∧ (X.map ψ = ⊥ ∨ ∃ x ∈ X.map ψ, x ∈ B⁰) := by
  refine ⟨h.1.map ψ, ?_⟩
  rcases h.2 with h0 | ⟨x, hx, hx0⟩
  · left
    rw [h0, Ideal.map_bot]
  · exact Or.inr ⟨ψ x, Ideal.mem_map_of_mem ψ hx, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.map_mem_nonZeroDivisors_of_flat ψ hψ hx0⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal_map_of_smooth : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterIdealSmoothBaseChange.{u} := by
  intro k _ _ A B _ _ _ _ _ _ _ _ f hf r 𝔞 IS I ID m
  letI : Algebra A B := (f : A →+* B).toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : Algebra.Smooth A B := RingHom.smooth_algebraMap.mp hf
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hψ : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  change (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m).map (algebraMap A B) = _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal (𝔞.map (algebraMap A B)) (IS.map (algebraMap A B))
    (I.map (algebraMap A B)) (fun D => (ID D).map (algebraMap A B)) m
  obtain ⟨n, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian 𝔞)
  have hcB : Ideal.span (Set.range (algebraMap A B ∘ c)) = 𝔞.map (algebraMap A B) := by
    rw [← hc, Ideal.map_span, Set.range_comp]
  rw [traceCenterIdeal_eq_iInf_generators 𝔞 IS I ID m c hc (fg_and_bot_or_exists_nonZeroDivisor I) (fun D => fg_and_bot_or_exists_nonZeroDivisor (ID D)),
    traceCenterIdeal_eq_iInf_generators _ _ _ _ m (algebraMap A B ∘ c) hcB (fg_and_regular_map_of_flat _ hψ (fg_and_bot_or_exists_nonZeroDivisor I))
      (fun D => fg_and_regular_map_of_flat _ hψ (fg_and_bot_or_exists_nonZeroDivisor (ID D))),
    map_iInf_fin_of_flat _ hψ]
  exact iInf_congr fun i => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChart_map_of_smooth k A B 𝔞 IS I ID m (c i) (fg_and_bot_or_exists_nonZeroDivisor I) (fun D => fg_and_bot_or_exists_nonZeroDivisor (ID D))

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.SmoothBaseChange
