import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem coeffVectorsFiniteSpanOfCommonLevel_of_isDiscreteBase {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk := by
  intro K _ _ σ ι _ R P hR _ hP
  classical
  have : IsNoetherianRing R := hD.isNoetherianRing_of_isPoint_or_isAffineChart hR
  let w : (σ →₀ ℕ) → (ι → R) := fun d a => ⟨MvPowerSeries.coeff d (P a), hP a d⟩
  have hfg : (Submodule.span R (Set.range w)).FG := IsNoetherian.noetherian _
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have hT' : ∀ t, t ∈ T → ∃ d, w d = t := fun t ht => hT ht
  choose! idx hidx using hT'
  refine ⟨T.image idx, fun d => ?_⟩
  have hd : w d ∈ Submodule.span R (w '' ((T.image idx : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ))) := by
    have h1 : w d ∈ Submodule.span R (T : Set (ι → R)) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨d, rfl⟩
    refine Submodule.span_mono ?_ h1
    intro t ht
    exact ⟨idx t, by simpa using ⟨t, ht, rfl⟩, hidx t ht⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun R).1 hd
  refine ⟨fun e => if h : e ∈ T.image idx then ((c ⟨e, h⟩ : R) : K) else 0, fun e => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs
    exacts [(c _).2, R.zero_mem]
  have h2 := congrArg (fun z : R => (z : K)) (congrFun hc a)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [← Finset.sum_coe_sort (T.image idx), show MvPowerSeries.coeff d (P a) = ((w d a : R) : K) from rfl, ← h2]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

theorem coeffVectorsFiniteSpanOfCommonLevel_atAllLevels : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffVectorsFiniteSpanOfCommonLevel vk :=
  fun _ _ _ _ L => coeffVectorsFiniteSpanOfCommonLevel_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
