import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.WeightProjections
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentProducts
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_mul {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (x * y) = ∑ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m x * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n - m) y := by
  have hr : ∀ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights x, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m x * y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := fun m _ => by
    obtain ⟨a, ha⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m x)
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, ha, hb]⟩
  conv_lhs => rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component hx, Finset.sum_mul]
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_sum _ _ hr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show n = (n - m) + m by abel, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mul_homogeneous (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component m x) hy, sub_add_cancel, mul_comm]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mul_mem_range_laurentEmbedding {x y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (hy : y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) :
    x * y ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, map_mul _ a b⟩

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentsIn (N : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : Prop := z ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n z ∈ N

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.componentsIn_span (R : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hR : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded R) (S : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hS : ∀ z ∈ S, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentsIn (Submodule.span R S : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) z) :
    ∀ w ∈ Submodule.span R S, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentsIn (Submodule.span R S : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) w := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz => exact hS z hz
  | zero =>
    refine ⟨⟨0, map_zero _⟩, fun n => ?_⟩
    rw [← map_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_embedding, coeff_zero, Finsupp.zero_apply, single_zero, map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨?_, fun n => ?_⟩
    · obtain ⟨a, ha⟩ := hx.1
      obtain ⟨b, hb⟩ := hy.1
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_add hx.1 hy.1]
      exact Submodule.add_mem _ (hx.2 n) (hy.2 n)
  | smul a x _ hx =>
    have hR' := hR a a.2
    have ea : a • x = (a : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * x := rfl
    refine ⟨?_, fun n => ?_⟩
    · rw [ea]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mul_mem_range_laurentEmbedding hR'.1 hx.1
    · rw [ea, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_mul hR'.1 hx.1]
      refine Submodule.sum_mem _ fun m _ => ?_
      have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (a : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n - m) x = (⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m (a : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), hR'.2 m⟩ : R) • _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n - m) x := rfl
      rw [e]
      exact Submodule.smul_mem _ _ (hx.2 (n - m))

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.span_mono_subalgebra {X O : Subalgebra A K} (h : X ≤ O) (S : Set K) {w : K} (hw : w ∈ Submodule.span X S) :
    w ∈ Submodule.span O S := by
  induction hw using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨(a : K), h a.2⟩ : O) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.denominatorSet_span (X : Subalgebra A K) {d : K} (hd : d ∈ X) (S : Set K) {v : K}
    (hv : v ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra X hd) S) : ∃ N : ℕ, d ^ N * v ∈ Submodule.span X S := by
  induction hv using Submodule.span_induction with
  | mem z hz => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hz⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : d ^ (N + M) * (x + y) = (⟨d ^ M, X.pow_mem hd M⟩ : X) • (d ^ N * x) +
        (⟨d ^ N, X.pow_mem hd N⟩ : X) • (d ^ M * y) := by
      show _ = d ^ M * (d ^ N * x) + d ^ N * (d ^ M * y)
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hN) (Submodule.smul_mem _ _ hM)
  | smul a x _ hx =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_awaySubalgebra hd).1 a.2
    refine ⟨M + N, ?_⟩
    have e : d ^ (M + N) * (a • x) = (⟨d ^ M * a, hM⟩ : X) • (d ^ N * x) := by
      show d ^ (M + N) * ((a : K) * x) = d ^ M * a * (d ^ N * x)
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hN

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_of_mem_localizations (X : Subalgebra A K) (N : Submodule X K) (w : K) {ι : Type*} (s : Finset ι) (d : ι → X)
    (hspan : Ideal.span (d '' (s : Set ι)) = ⊤) (hloc : ∀ t ∈ s, ∃ n : ℕ, ((d t : K) ^ n * w) ∈ N) : w ∈ N := by
  classical
  let J : Ideal X :=
    { carrier := {x | (x : K) * w ∈ N}
      add_mem' := fun {x y} hx hy => by
        show ((x + y : X) : K) * w ∈ N
        rw [Subalgebra.coe_add, add_mul]
        exact N.add_mem hx hy
      zero_mem' := by
        show ((0 : X) : K) * w ∈ N
        rw [Subalgebra.coe_zero, zero_mul]
        exact N.zero_mem
      smul_mem' := fun c x hx => by
        show ((c * x : X) : K) * w ∈ N
        rw [Subalgebra.coe_mul, mul_assoc]
        exact N.smul_mem c hx }
  choose! n hn using hloc
  let M : ℕ := ∑ t ∈ s, n t
  have hM : ∀ t ∈ s, d t ^ M ∈ J := by
    intro t ht
    have hle : n t ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
    show ((d t ^ M : X) : K) * w ∈ N
    rw [← Nat.sub_add_cancel hle, pow_add, Subalgebra.coe_mul, mul_assoc, Subalgebra.coe_pow,
      Subalgebra.coe_pow]
    exact N.smul_mem (d t ^ (M - n t)) (hn t ht)
  have htop := Ideal.span_pow_eq_top _ hspan M
  have hle : Ideal.span ((fun x : X => x ^ M) '' (d '' (s : Set ι))) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact hM t ht
  have h1 : (1 : X) ∈ J := hle (htop ▸ Submodule.mem_top)
  have h2 : ((1 : X) : K) * w ∈ N := h1
  rwa [Subalgebra.coe_one, one_mul] at h2

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentProducts
