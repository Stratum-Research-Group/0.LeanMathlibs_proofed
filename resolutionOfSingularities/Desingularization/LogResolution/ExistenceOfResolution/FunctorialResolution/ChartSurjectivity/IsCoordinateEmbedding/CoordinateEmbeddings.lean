import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.SameCenterComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalMoveLifts.MoveLiftUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.CoordinateEmbeddings
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {n m : ℕ} (e : Fin n → Fin m)

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong {β : Type*} (f : Fin n → β) (d : β) (k : Fin m) : β :=
  if h : ∃ i, e i = k then f h.choose else d

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply {β : Type*} (he : Function.Injective e) (f : Fin n → β) (d : β) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e f d (e i) = f i := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong
  rw [dif_pos h]
  exact congrArg f (he h.choose_spec)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_of_not_mem_range {β : Type*} (f : Fin n → β) (d : β) (k : Fin m) (hk : ¬ ∃ i, e i = k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e f d k = d := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong
  rw [dif_neg hk]

end

section

variable {n n' m : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart m S'') (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C'')
    (e : Fin n → Fin m) : Prop where
  inj : Function.Injective e
  coordinate_eq : ∀ i, C''.coord (e i) = Ψ.Φ (Φ.Φ (C.coord i))
  mem_xIndices_iff : ∀ i, e i ∈ C''.xs ↔ i ∈ C.xs
  xIndices_subset_range : ∀ k ∈ C''.xs, ∃ i, e i = k
  exponent_eq : ∀ i, C''.α (e i) = C.α i
  g_eq : C''.g = Ψ.Φ (Φ.Φ C.g)

variable {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C'} {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart m S''} {Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C''}
  {e : Fin n → Fin m}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.exponent_eq_zero_off_range (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding C C' Φ C'' Ψ e) (k : Fin m) (hk : ¬ ∃ i, e i = k) : C''.α k = 0 :=
  C''.α_zero k fun hx => hk (h.xIndices_subset_range k hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.prod_eq {M : Type*} [CommMonoid M] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding C C' Φ C'' Ψ e) (f : Fin n → M) (g : Fin m → M)
    (hf : ∀ i, f i = g (e i) ^ C''.α (e i)) :
    ∏ k, g k ^ C''.α k = ∏ i, f i := by
  symm
  refine Fintype.prod_of_injective e h.inj f (fun k => g k ^ C''.α k) (fun k hk => ?_) hf
  rw [h.exponent_eq_zero_off_range k (by simpa using hk), pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.nu_eq (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding C C' Φ C'' Ψ e) (i : Fin n) : C''.logCoordOrOne (e i) = Ψ.Φ (Φ.Φ (C.logCoordOrOne i)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  by_cases hi : i ∈ C.xs
  · rw [if_pos ((h.mem_xIndices_iff i).2 hi), if_pos hi, h.coordinate_eq]
  · rw [if_neg (fun hx => hi ((h.mem_xIndices_iff i).1 hx)), if_neg hi, map_one, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.definingElement_eq (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding C C' Φ C'' Ψ e) : C''.equation p = Ψ.Φ (Φ.Φ (C.equation p)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
  rw [h.g_eq, map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast, map_prod, map_prod]
  congr 2
  refine h.prod_eq _ _ fun i => ?_
  rw [h.coordinate_eq, h.exponent_eq, map_pow, map_pow]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.CoordinateEmbeddings
