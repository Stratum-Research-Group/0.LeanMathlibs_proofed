import Desingularization.SemistableReduction.SeriesFamilies.PointsOfLocalization
namespace Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels MvPowerSeries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem point_map_zero (w : Desingularization.LogRegularModels.SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem exists_lt_one_bound_of_finset (w : Desingularization.LogRegularModels.SeminormPoint k K) {z : Subalgebra k K} (T : Finset z) (hT : ∀ t ∈ T, w.v t < 1) :
    ∃ M, M < 1 ∧ 0 ≤ M ∧ ∀ t ∈ T, w.v t ≤ M := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, le_refl _, by simp⟩
  | insert t T _ ih =>
    obtain ⟨M, h1, h0, hM⟩ := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
    refine ⟨max (w.v t) M, max_lt (hT t (Finset.mem_insert_self _ _)) h1, le_max_of_le_right h0, ?_⟩
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact le_max_left _ _
    · exact (hM s hs).trans (le_max_right _ _)

theorem valuation_le_of_mem_span (w : Desingularization.LogRegularModels.SeminormPoint k K) {z : Subalgebra k K} (hw : w.HasCenter z) (T : Set z) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ T, w.v t ≤ M) : ∀ y ∈ Ideal.span T, w.v (y : K) ≤ M := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hM x hx
  | zero => rw [ZeroMemClass.coe_zero, point_map_zero]; exact hM0
  | add x y _ _ hx hy =>
    show w.v ((x : K) + y) ≤ M
    exact (w.add _ (hw.1 x.2) _ (hw.1 y.2)).trans (max_le hx hy)
  | smul a x _ hx =>
    show w.v ((a : K) * x) ≤ M
    rw [w.mul _ (hw.1 a.2) _ (hw.1 x.2)]
    exact (mul_le_of_le_one_left (w.nonneg _) (hw.2 a a.2).1).trans hx

theorem exists_lt_one_bound_of_isNoetherianRing (w : Desingularization.LogRegularModels.SeminormPoint k K) {z : Subalgebra k K} [IsNoetherianRing z] (hw : w.HasCenter z) (S : Set z)
    (hS : ∀ s ∈ S, w.v s < 1) : ∃ M, M < 1 ∧ ∀ s ∈ S, w.v s ≤ M := by
  classical
  let a : Set (Ideal z) := {J | ∃ T : Finset z, (T : Set z) ⊆ S ∧ J = Ideal.span (T : Set z)}
  have ha : a.Nonempty := ⟨Ideal.span ((∅ : Finset z) : Set z), ∅, by simp, rfl⟩
  obtain ⟨N, ⟨T, hTS, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian z z) a ha
  obtain ⟨M, h1, h0, hM⟩ := exists_lt_one_bound_of_finset w T (fun t ht => hS t (hTS ht))
  refine ⟨M, h1, fun s hs => ?_⟩
  have hsT : s ∈ Ideal.span (T : Set z) := by
    by_contra hn
    apply hmax (Ideal.span ((insert s T : Finset z) : Set z))
      ⟨insert s T, by rw [Finset.coe_insert]; exact Set.insert_subset hs hTS, rfl⟩
    refine lt_of_le_of_ne (Ideal.span_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _))
      (fun he => hn (he ▸ Ideal.subset_span (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)))
  exact valuation_le_of_mem_span w hw T h0 hM s hsT

theorem gaussNorm_eq_one_iff (w : Desingularization.LogRegularModels.SeminormPoint k K) {z : Subalgebra k K} [IsNoetherianRing z] (hw : w.HasCenter z) {σ : Type}
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : Desingularization.SemistableReduction.BallPresentations.gaussNorm w F = 1 ↔ ∃ d, Desingularization.LogRegularModels.IsUnitIn z (coeff d F) := by
  have hle : ∀ d, w.v (coeff d F) ≤ 1 := fun d => (hw.2 _ (hF d)).1
  have bdd : BddAbove (Set.range fun d => w.v (coeff d F)) := ⟨1, by rintro _ ⟨d, rfl⟩; exact hle d⟩
  unfold Desingularization.SemistableReduction.BallPresentations.gaussNorm
  constructor
  · intro he
    by_contra hn
    have hn' : ∀ d, ¬ Desingularization.LogRegularModels.IsUnitIn z (coeff d F) := fun d hd => hn ⟨d, hd⟩
    obtain ⟨M, hM1, hM⟩ := exists_lt_one_bound_of_isNoetherianRing w hw {y : z | ∃ d, (y : K) = coeff d F} (by
      rintro y ⟨d, hd⟩; rw [hd]; exact (hw.2 _ (hF d)).2.2 (hn' d))
    have : (⨆ d, w.v (coeff d F)) ≤ M := ciSup_le fun d => hM ⟨coeff d F, hF d⟩ ⟨d, rfl⟩
    linarith
  · rintro ⟨d, hd⟩
    have h1 : w.v (coeff d F) = 1 := (isUnitIn_iff_valuation_eq_one hw (hF d)).1 hd
    exact le_antisymm (ciSup_le hle) (h1.symm.le.trans (le_ciSup bdd d))

theorem isGenericTranslate_of_eq_gaussNorm : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra k K} {w η : Desingularization.LogRegularModels.SeminormPoint k K}
    (τ : K → MvPowerSeries σ K), IsNoetherianRing z → PreservesCoeffs τ z → w.HasCenter z → η.HasCenter ξ → ξ ∈ Desingularization.LogRegularModels.spec z →
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ := by
  intro K _ _ σ z ξ w η τ hN hK hw hη hξ he
  refine ⟨hξ, fun f hf => ?_⟩
  obtain ⟨p, hp, hpe⟩ := hξ
  have hfξ : f ∈ ξ := hpe ▸ le_localizationAt z p hf
  rw [isUnitIn_iff_valuation_eq_one hη hfξ, he f hf]
  exact gaussNorm_eq_one_iff w hw (hK f hf)
end Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints
