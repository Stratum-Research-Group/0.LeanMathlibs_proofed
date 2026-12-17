import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FiberCardinality
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma valuation_coeff_map {n j : ℕ} (hj : j ≤ n) {A B : Type u} [NormedField A] [NormedField B] (i : A →+* B) (f : series n A)
    (I : valuationVector n j →₀ ℕ) : coordinateValuation hj (map i f) I = map i (coordinateValuation hj f I) := by
  ext J; simp only [coeff_map]; rfl

lemma eval_subst {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {W : Fin j → series j Q} (hW : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (W m) ∧ constantCoeff (W m) = 0) {f : series j Q} (hf : IsBounded f)
    {a : Fin j → Q} (ha : IsInDomain a) : evalAt a (subst W f) = evalAt (fun m => evalAt a (W m)) f := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  rw [← comp_eq_subst (fun m => (hW m).2)]
  exact evalAt_comp (fun m => ⟨(hW m).1, by rw [(hW m).2, norm_zero]; exact hρ0⟩) hρ0 hρ1 hρ hf

lemma flat_of_sub {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
    {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} (Y : TowerLayer L) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [Algebra k Q] (i : E.Q →+* Q) (hi : HullDynamics.iso i) {η'' : K →ₐ[k] Q} (S'' : ChartPredatum p η'' t j)
    (hΦ : ∀ (h : Y.S.M) (h' : S''.M), (h' : K) = h → S''.Φ h' = map i (Y.S.Φ h))
    (hq : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Y.w m) ∧ constantCoeff (Y.w m) = 0) :
    ∀ a a', IsInDomain a → IsInDomain a' → (∀ m, evalAt a (map i (Y.w m)) = evalAt a' (map i (Y.w m))) →
      IsRelated S'' hj .flat a a' := by
  intro a a' ha ha' h
  have hW' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map i (Y.w m)) ∧ constantCoeff (map i (Y.w m)) = 0 := fun m =>
    ⟨fun I => by rw [coeff_map, hi]; exact (hq m).1 I, by rw [constantCoeff_map, (hq m).2, map_zero]⟩
  refine ⟨ha, ha', fun m => ?_⟩
  have hf : IsBounded (map i (Y.β' m)) := by
    obtain ⟨C, hC⟩ := (Y.fac m).1
    exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩
  have hb : beta S'' hj m = subst (fun m => map i (Y.w m)) (map i (Y.β' m)) := by
    have h2 := (Y.fac m).2
    unfold beta at h2 ⊢
    rw [hΦ ⟨_, Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ ⟨_, S''.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl, valuation_coeff_map, h2,
      map_subst (hasSubst_of_constantCoeff_zero fun m => (hq m).2)]
  rw [hb, eval_subst hW' hf ha, eval_subst hW' hf ha']
  congr 1; funext m'; exact h m'

lemma aut_ext (hU : HullDynamics.universalExtension.{u}) {k A B : Type u} [Field k] [NormedField A] [NormedField B]
    [IsUltrametricDist B] [Algebra k A] [Algebra k B] (hB : HullDynamics.IsMaximallyComplete B) (i : A →ₐ[k] B)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (g : A ≃ₐ[k] A) (hg : HullDynamics.iso g) :
    ∃ g' : B ≃ₐ[k] B, HullDynamics.iso g' ∧ ∀ x, g' (i x) = i (g x) := by
  set e := RingHom.rangeRestrictFieldEquiv (i : A →+* B) with he
  have he' : ∀ y, ((e y : (i : A →+* B).fieldRange) : B) = i y := fun y => rfl
  let σ : (i : A →+* B).fieldRange →+* B :=
    ((i : A →+* B).comp (g : A →+* A)).comp (e.symm : (i : A →+* B).fieldRange →+* A)
  have hσ : ∀ x, σ x = i (g (e.symm x)) := fun x => rfl
  have hx : ∀ x : (i : A →+* B).fieldRange, i (e.symm x) = x := fun x => by
    rw [← he', RingEquiv.apply_symm_apply]
  obtain ⟨g'', hg'', hg''σ⟩ := hU B hB (i : A →+* B).fieldRange σ
    (fun x => by rw [hσ, hi, hg, ← hi, hx]) (Or.inr (by
      ext y; constructor
      · rintro ⟨x, rfl⟩; rw [hσ]; exact ⟨_, rfl⟩
      · rintro ⟨a, rfl⟩
        refine ⟨e (g.symm a), ?_⟩
        rw [hσ, RingEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]; rfl))
  have hcomm : ∀ x, g'' (i x) = i (g x) := fun x => by
    have := hg''σ (e x); rw [he', hσ, RingEquiv.symm_apply_apply] at this; exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := g'') (fun c => ?_), hg'', fun x => hcomm x⟩
  rw [← i.commutes, hcomm, AlgEquiv.commutes]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
