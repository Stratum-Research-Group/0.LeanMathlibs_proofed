import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFormExpansion
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem grp_of_isLevelFormPresentation {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p')
    (hg : p.HasGroupLaw) : p'.IsGroupLaw := by
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := p'
  obtain ⟨hN, hT, hε, hτ⟩ := h
  dsimp only at hN hT hε hτ ⊢
  subst hN
  have mp : ∀ y, map L.incl (τ' y) = p.τ (L.incl y) := fun y => by
    ext d; rw [coeff_map, hτ]; simp
  have hε' : ∀ i, ε' i = p.ε i := fun i => by simpa using hε i
  have ha' : HasSubst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if ε' i then C T' * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) L.formField)) := by
    refine hasSubst_of_constantCoeff_zero fun s => ?_
    split_ifs <;> simp
  have hsub : (fun i => map L.incl ((X (Sum.inl i) + X (Sum.inr i) +
      (if ε' i then C T' * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) L.formField))) =
      (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) := by
    funext i; rw [hε' i]; split_ifs <;> simp [map_X, map_C, hT]
  intro f
  ext d
  apply L.incl.injective
  rw [← coeff_map, ← coeff_map, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.map_compExpand L _ _ _ _ mp mp, map_subst ha', hsub, mp]
  exact congrArg (coeff d) (hg (L.incl f))

theorem exists_isReparam_of_isLevelFormPresentation {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {K₀ : Subfield K} (hK : (K₀ : Set K) ⊆ Set.range L.incl) {R : Subalgebra g.vE.integer K}
    {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField} (hp : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') (hq : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L q q')
    {c : Fin p.N → MvPowerSeries (Fin q.N) K} (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsChangeOfParameters R c) (hc0 : ∀ a d, coeff d (c a) ∈ K₀)
    (hid : ∀ f, q.τ f = subst c (p.τ f)) :
    ∃ c' : Fin p'.N → MvPowerSeries (Fin q'.N) L.formField, Desingularization.SemistableReduction.BallPresentations.IsReparametrization (L.comapSubalgebra R) c' ∧ ∀ f, q'.τ f = subst c' (p'.τ f) := by
  obtain ⟨Np, τp, idp, Tp, εp, fxp⟩ := p'
  obtain ⟨Nq, τq, idq, Tq, εq, fxq⟩ := q'
  obtain ⟨hNp, -, -, hτp⟩ := hp
  obtain ⟨hNq, -, -, hτq⟩ := hq
  dsimp only at hNp hNq hτp hτq ⊢
  subst hNp hNq
  have mp : ∀ y, map L.incl (τp y) = p.τ (L.incl y) := fun y => by
    ext d; rw [coeff_map, hτp]; simp
  have mq : ∀ y, map L.incl (τq y) = q.τ (L.incl y) := fun y => by
    ext d; rw [coeff_map, hτq]; simp
  obtain ⟨hc1, hN, hdet⟩ := hc
  choose cc hcc using fun a d => hK (hc0 a d)
  let c' : Fin p.N → MvPowerSeries (Fin q.N) L.formField := fun a d => cc a d
  have mc : ∀ a, map L.incl (c' a) = c a := fun a => by ext d; rw [coeff_map]; exact hcc a d
  have h0 : ∀ a, constantCoeff (c' a) = 0 := fun a => by
    apply L.incl.injective
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_map, mc, coeff_zero_eq_constantCoeff_apply, (hc1 a).2.1, map_zero]
  have ha' : HasSubst c' := hasSubst_of_constantCoeff_zero h0
  have hdm : L.incl (Matrix.det (Matrix.of fun i l : Fin p.N => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (c' i))) =
      Matrix.det (Matrix.of fun i l : Fin p.N => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (c i)) := by
    rw [RingHom.map_det]; congr 1; ext i l; simp [← mc, coeff_map]
  refine ⟨c', ⟨fun a => ⟨fun d => ?_, h0 a⟩, hN, ?_, ?_, ?_⟩, fun f => ?_⟩
  · show L.incl (coeff d (c' a)) ∈ R
    rw [← coeff_map, mc]; exact (hc1 a).1 d
  · show L.incl _ ∈ R
    rw [hdm]; exact hdet.1
  · intro h; apply hdet.2.1; rw [← hdm, h, map_zero]
  · show L.incl _ ∈ R
    rw [map_inv₀, hdm]; exact hdet.2.2
  · ext d
    apply L.incl.injective
    rw [← coeff_map, ← coeff_map, mq, map_subst ha', mp, hid]
    congr 2
    funext a; exact (mc a).symm
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
