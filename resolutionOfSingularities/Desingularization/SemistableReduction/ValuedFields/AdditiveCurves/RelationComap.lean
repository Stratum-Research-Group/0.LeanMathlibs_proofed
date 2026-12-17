import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegrallyClosedAdjoin
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {β : Fin j → G.O} {m₀ r : ℕ}
  {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {s : ℝ}

lemma relation_comap {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H}
    (h : Relation G β M b s (σ.comp S) (σ.comp T)) : Relation G β M b s S T := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, n1, n1'⟩ := h
  have nbc : ∀ {S T : G.E →+* H}, NormalBasis G M s (σ.comp S) (σ.comp T) → NormalBasis G M s S T := by
    intro S T h a c
    have hS : (M.map S).det ≠ 0 := by
      rw [show (M.map S).det = S M.det from (RingHom.map_det S M).symm]
      exact (map_ne_zero S).mpr hM
    have e1 : ∀ R : G.E →+* H, M.map (σ.comp R) = (M.map R).map σ := fun R => by
      rw [Matrix.map_map]; rfl
    have := h a c
    rwa [e1, e1, map_inv σ hS, ← Matrix.map_mul, Matrix.map_apply, hσ] at this
  refine ⟨⟨fun x => ⟨?_, ?_⟩, fun c => σ.injective (hP c), fun m => σ.injective (hβ m)⟩,
    ⟨d, hd0, hd1, fun x => ?_⟩, fun i => σ.injective (hb i), nbc n1, nbc n1'⟩
  · have := (hn x).1; simpa [hσ] using this
  · have := (hn x).2; simpa [hσ] using this
  · have := hd x; simpa [← map_sub, hσ] using this

end

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GlobalFrame p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {S : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖)
include hS

lemma point_zero (π : G.E) (hπ0 : 0 < ‖π‖) (T : G.E →+* Q) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖)
    (hβ : ∀ i, T (G.ψ (β i)) = S (G.ψ (β i)))
    (hr : ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖) :
    (∀ m, ‖(T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π‖ ≤ 1) ∧
    ∀ i, evalAt (fun m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π)
      (map S (equationSystem G β π i)) = 0 := by
  have := charP_residueField G
  have hSπ : S π ≠ 0 := by rw [← norm_pos_iff, hS]; exact hπ0
  refine ⟨fun m => ?_, fun i => ?_⟩
  · rw [norm_div, hS]; exact (div_le_one hπ0).mpr (hr m)
  obtain ⟨ha, hTe⟩ := eq_expansion G.taylor_le hS G.taylor_coeff G.opb G.taylor_unit T hT hd0 hd1 hd
  have hpt : (fun m => S π * ((T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π)) =
      fun m => T (G.ψ (G.u m)) - S (G.ψ (G.u m)) := by
    funext m; field_simp
  have hz : ∀ m, ‖S π * ((T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π)‖ < 1 := by
    intro m; have := congrFun hpt m; rw [this]; exact ha m
  rw [eval_system β hS π hz i, expansion_apply, hpt, ← expansion_apply G.taylor_le hS ha, ← hTe, hβ, sub_self]

lemma points_finite (hFZ : FiniteZeros.{u}) (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) :
    {T : G.E →+* Q | (∀ x, ‖T x‖ = ‖x‖) ∧ (∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) ∧
      (∀ i, T (G.ψ (β i)) = S (G.ψ (β i))) ∧
      ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖}.Finite := by
  have := charP_residueField G
  have hSπ : S π ≠ 0 := by rw [← norm_pos_iff, hS]; exact hπ0
  let f : (G.E →+* Q) → Fin j → Q := fun T m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π
  refine Set.Finite.of_finite_image (f := f) ((finite_of_separable β hS hFZ hj π hπ0 hπ1).1.subset ?_) ?_
  · rintro _ ⟨T, ⟨hT, ⟨d, hd0, hd1, hd⟩, hβ, hr⟩, rfl⟩
    exact point_zero β hS π hπ0 T (fun x => (hT x).le) hd0 hd1 hd hβ hr
  · rintro T ⟨hT, ⟨d, hd0, hd1, hd⟩, -, -⟩ T' ⟨hT', ⟨d', hd0', hd1', hd'⟩, -, -⟩ hf
    have hu : ∀ m, T (G.ψ (G.u m)) = T' (G.ψ (G.u m)) := fun m => by
      have := congrFun hf m
      simp only [f] at this
      rw [div_left_inj' hSπ] at this
      exact sub_left_injective this
    refine unique G.opb T T' (fun x => (hT x).le) (le_max_of_le_left hd0) (max_lt hd1 hd1')
      (fun x => ?_) hu
    have e : T x - T' x = (T x - S x) - (T' x - S x) := by ring
    rw [e]
    exact (natSub_le _ _).trans (max_le ((hd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))) ((hd' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
