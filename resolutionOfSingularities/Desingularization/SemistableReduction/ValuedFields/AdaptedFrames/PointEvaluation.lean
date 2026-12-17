import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialExtension
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

lemma sum_finset_eq_sum_fin {M X : Type*} [AddCommMonoid X] (s : Finset M) (F : M → X) :
    ∑ h ∈ s, F h = ∑ i : Fin s.card, F (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s F]
  exact Fintype.sum_equiv s.equivFin _ _ (fun x => by simp)

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma mem_subgroup_equiv {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := hg x hx
  have : g x = x + (g x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
  exact max_eq_left h.le

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma hasBoundedCoeffs_seriesMap (S : ChartPredatum p η t j) (h : S.M) : IsBounded (S.Φ h) := ⟨‖η h‖, S.vc.contr h⟩

noncomputable def pointHom (S : ChartPredatum p η t j) (e : Fin n → P) (he : ∀ i, ‖e i‖ < 1) : S.M →* P where
  toFun h := evalAt e (S.Φ h)
  map_one' := by rw [map_one, eval_one]
  map_mul' x y := by rw [map_mul, eval_mul he (hasBoundedCoeffs_seriesMap S x) (hasBoundedCoeffs_seriesMap S y)]

lemma pointEvalHom_apply (S : ChartPredatum p η t j) (e : Fin n → P) (he : ∀ i, ‖e i‖ < 1) (h : S.M) :
    pointHom S e he h = evalAt e (S.Φ h) := rfl

end
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ}

lemma mem_subgroup_equiv_symm {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) : ‖g.symm x‖ = ‖x‖ := by
  have := mem_subgroup_equiv hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

theorem restriction_succ (hbig : LargeAction k P) (H : NormalHull η M B₀ m)
    {ζ' ζ'' : Fin m → P} (hζ' : ∀ l, ‖ζ' l‖ ≤ 1) (hζ'' : ∀ l, ‖ζ'' l‖ ≤ 1)
    (hclose : ∀ l, ‖ζ'' l - ζ' l‖ < 1)
    (Q'' : M →* P) (hQ'' : ∀ h, Q'' h = evalAt ζ'' (H.ex h)) :
    ∃ g : P ≃ₐ[k] P, MemValueGroup g ∧ (∀ h : M, g (η (h : K)) = evalAt ζ' (H.ex h)) ∧
      ∃ ζ₀ : Fin m → P, (∀ l, ‖ζ₀ l‖ < 1) ∧ ∀ h, g.symm (Q'' h) = evalAt ζ₀ (H.ex h) := by
  classical
  let E₀ : FieldExtensionData k P := { Q := P, big := hbig, i := AlgHom.id k P, iso := fun _ => rfl }
  obtain ⟨g, hgG, hg, hn⟩ := H.trans E₀ ζ' hζ'
  have hmap : ∀ f : MvPowerSeries (Fin m) P, map (E₀.i : P →+* E₀.Q) f = f := fun f => by
    ext I; simp [E₀]
  have hg' : ∀ h : M, g (η (h : K)) = evalAt ζ' (H.ex h) := fun h => by
    have := hg h; rw [hmap] at this; exact this
  have hn' : ∀ (s : Finset M) (c : M → P),
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ h ∈ s, g (c h) • H.ex h) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ h ∈ s, c h • H.ex h) := fun s c => by
    rw [sum_finset_eq_sum_fin s (fun h => g (c h) • H.ex h), sum_finset_eq_sum_fin s (fun h => c h • H.ex h)]
    have := hn s.card (fun i => c (s.equivFin.symm i)) (fun i => s.equivFin.symm i)
    simp only [hmap] at this
    exact this
  have hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (H.ex h) := H.restr
  let Q₀ : M →* P := (g.symm.toRingEquiv.toRingHom.toMonoidHom).comp Q''
  have hQ₀ : ∀ h, Q₀ h = g.symm (Q'' h) := fun h => rfl
  have hgs : ∀ (s : Finset M) (c : M → P),
      ∑ h ∈ s, c h * g.symm (Q'' h) = g.symm (∑ h ∈ s, g (c h) * Q'' h) := fun s c => by
    rw [map_sum]; simp only [map_mul, AlgEquiv.symm_apply_apply]
  have hbd : ∀ (s : Finset M) (c : M → P), ‖∑ h ∈ s, c h * Q₀ h‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ h ∈ s, c h • H.ex h) := by
    intro s c
    simp only [hQ₀]
    rw [hgs, mem_subgroup_equiv_symm hgG, ← hn' s c]
    simp only [hQ'']
    rw [← eval_sum_smul s _ _ hζ'' fun h _ => hr h]
    exact norm_eval_le hζ'' _ (isBounded_of_restrict (isRestriction_sum _ _ _ fun h _ => hr h))
  obtain ⟨ζ₀, hζ₀1, hζ₀⟩ := hull_point H.ex hr H.coord Q₀ hbd
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_radius (a := fun l => ζ'' l - ζ' l) hclose
  refine ⟨g, hgG, hg', ζ₀, fun l => ?_, fun h => by rw [← hQ₀, hζ₀]⟩
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (H.coord l)
  rw [Finsupp.sum] at hc
  have hF : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ h ∈ c.support, g (c h) • H.ex h) := isRestriction_sum _ _ _ fun h _ => hr h
  have e1 : ζ₀ l = g.symm (evalAt ζ'' (∑ h ∈ c.support, g (c h) • H.ex h)) := by
    have : ζ₀ l = evalAt ζ₀ (X l) := (eval_X _ _).symm
    rw [this, ← hc, eval_sum_smul _ _ _ hζ₀1 fun h _ => hr h]
    simp only [← hζ₀, hQ₀]
    rw [hgs]
    simp only [hQ'']
    rw [eval_sum_smul _ _ _ hζ'' fun h _ => hr h]
  have e0 : ∑ h ∈ c.support, c h * η h = 0 := by
    have := congrArg constantCoeff hc
    rw [map_sum, constantCoeff_X] at this
    simpa [H.const] using this
  have e2 : evalAt ζ' (∑ h ∈ c.support, g (c h) • H.ex h) = 0 := by
    rw [eval_sum_smul _ _ _ hζ' fun h _ => hr h]
    rw [Finset.sum_congr rfl (fun h _ => by rw [← hg', ← map_mul]), ← map_sum, e0, map_zero]
  have hs1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ h ∈ c.support, g (c h) • H.ex h) = 1 := by
    rw [hn', hc, supNorm_X]
  rw [e1, mem_subgroup_equiv_symm hgG, ← sub_zero (evalAt ζ'' _), ← e2]
  calc _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ h ∈ c.support, g (c h) • H.ex h) * δ :=
        norm_eval_sub_point_le hζ'' hζ' hδ0 hδ hF
    _ = δ := by rw [hs1, one_mul]
    _ < 1 := hδ1

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
