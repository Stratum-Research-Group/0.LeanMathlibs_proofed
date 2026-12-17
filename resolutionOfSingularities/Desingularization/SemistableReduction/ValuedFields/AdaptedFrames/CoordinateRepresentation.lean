import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedSubsets
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

noncomputable def derivationAction (δ : S.AA ≃+* S.AA) (x : P) : P :=
  by classical exact if hx : x ∈ S.AA then (δ ⟨x, hx⟩ : P) else 0

lemma action_eq (δ : S.AA ≃+* S.AA) (y : S.AA) : S.derivationAction δ y = δ y := by
  rw [derivationAction, dif_pos y.2]

lemma action_mem {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {x : P} (hx : x ∈ S.K') : S.derivationAction δ x ∈ S.K' := by
  have := S.action_eq δ ⟨x, S.K'_AA x hx⟩
  simp only at this
  rw [this]; exact S.base δ hδ _ hx

lemma action_one (x : P) (hx : x ∈ S.AA) : S.derivationAction 1 x = x := by
  have := S.action_eq 1 ⟨x, hx⟩; simpa using this

structure CoordinateRepresentation where
  r : Fin m → ℕ
  p : (l : Fin m) → Fin (r l) → P
  h : (l : Fin m) → Fin (r l) → M
  eq : ∀ l, (X l : MvPowerSeries (Fin m) P) = ∑ s, p l s • S.ex (h l s)

structure CoordinateFrame where
  r : Fin m → ℕ
  h : (l : Fin m) → Fin (r l) → M
  F : (l : Fin m) → S.Frame (h l)
  q : (l : Fin m) → Fin (F l).D → P
  q1 : ∀ l t, ‖q l t‖ ≤ 1
  eq : ∀ l, (X l : MvPowerSeries (Fin m) P) = ∑ t, q l t • S.etaleMap (F l).h' (F l).A t

noncomputable def IsFinitelyGenerated (R : S.CoordinateRepresentation) (g : P ≃+* P) (l : Fin m) : MvPolynomial (Fin m) (residue P) :=
  reducedSeries (∑ s, g.symm (R.p l s) • S.ex (R.h l s))

noncomputable def derivative (C : S.CoordinateFrame) (δ : S.AA ≃+* S.AA) (l : Fin m) : MvPolynomial (Fin m) (residue P) :=
  ∑ t, MvPolynomial.C (residueElement (C.q l t)) * reducedSeries (∑ l', S.derivationAction δ ((C.F l).A t l') • S.ex ((C.F l).h' l'))

variable [CompleteSpace P]

lemma exists_completed_representation : Nonempty S.CoordinateRepresentation := by
  choose r p h eq using fun l => S.exists_finite_representation _ (S.coord l)
  exact ⟨⟨r, p, h, eq⟩⟩

lemma exists_frame_of_complete {A : Subfield P} (hA : S.Smallness A) : Nonempty S.CoordinateFrame := by
  choose r h F q q1 eq using fun l => S.frame_coord hA l
  exact ⟨⟨r, h, F, q, q1, eq⟩⟩

lemma isIntegral_linear {A : Subfield P} (hA : S.Smallness A) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K') (h : Fin r → M)
    (h1 : ‖∑ s, c s * η (h s)‖ ≤ 1) : IsIntegralElement (∑ s, c s • S.ex (h s)) :=
  (isIntegral_iff_supNorm_le_one (S.hasBoundedCoeffs_linear c h)).2 (by rw [S.supNorm_linear_eq hA.K'A hA.exA hA.small c hc h]; exact h1)

theorem completion_spec (R : S.CoordinateRepresentation) (g : P ≃+* P) (hgn : ∀ x, ‖g x‖ = ‖x‖) (hg : S.BoundedSubset (g : P →+* P))
    {z z' : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) (hz' : ∀ l, ‖z' l‖ ≤ 1)
    (hzz : ∀ h, g (evalAt z (S.ex h)) = evalAt z' (S.ex h)) (l : Fin m) :
    residueElement (z' l) = residueMap (g : P →+* P) hgn (MvPolynomial.eval (fun i => residueElement (z i)) (S.IsFinitelyGenerated R g l)) := by
  set f := ∑ s, g.symm (R.p l s) • S.ex (R.h l s)
  have hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := S.isRestricted_linear _ _
  have hf1 : IsIntegralElement f := by
    refine (isIntegral_iff_supNorm_le_one (hasBoundedCoeffs_of_isRestricted hf)).2 ?_
    have := hg (R.r l) (fun s => g.symm (R.p l s)) (R.h l)
    simp only [RingHom.coe_coe, RingEquiv.apply_symm_apply] at this
    rw [← this, ← R.eq l, supNorm_X]
  have e : z' l = g (evalAt z f) := by
    have e1 := eval_X z' l
    rw [R.eq l, isLinearMap_eval _ _ (fun s => S.restr _) hz'] at e1
    rw [← e1, isLinearMap_eval _ _ (fun s => S.restr _) hz, map_sum]
    simp only [map_mul, RingEquiv.apply_symm_apply, hzz]
  rw [e, IsFinitelyGenerated, ← reduction_eval hf hf1 hz]
  exact (reductionMap_reduction (g : P →+* P) hgn (evalAt z f)).symm

theorem map_restrict {A : Subfield P} (hA : S.Smallness A) (C : S.CoordinateFrame) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    {z w : Fin m → P} (hz : ∀ l, ‖z l‖ ≤ 1) (hw : ∀ l, ‖w l‖ ≤ 1) (hmov : MovedSet η S.ex S.K' δ z w)
    (l : Fin m) : residueElement (w l) = MvPolynomial.eval (fun i => residueElement (z i)) (S.derivative C δ l) := by
  set F := C.F l
  have het : ∀ t, ‖evalAt w (S.etaleMap F.h' F.A t)‖ ≤ 1 := fun t => by
    refine (norm_eval_le hw _ (hasBoundedCoeffs_of_isRestricted (S.isRestriction _ _ t))).trans ?_
    rw [etaleMap, S.supNorm_linear_eq hA.K'A hA.exA hA.small _ (fun l' => F.hA t l')]; exact F.orth.1 t
  have hδrow : ∀ t, ‖∑ l', S.derivationAction δ (F.A t l') * η (F.h' l')‖ ≤ 1 := fun t => by
    have e : ∑ l', S.derivationAction δ (F.A t l') * η (F.h' l') =
        ∑ l', (δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩ : P) * η (F.h' l') := by
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← S.action_eq δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
    rw [e, S.sum_single hδ, S.iso δ hδ]
    push_cast
    exact F.orth.1 t
  have hδi : ∀ t, IsIntegralElement (∑ l', S.derivationAction δ (F.A t l') • S.ex (F.h' l')) := fun t =>
    S.isIntegral_linear hA _ (fun l' => S.action_mem hδ (F.hA t l')) _ (hδrow t)
  have hrow : ∀ t, residueElement (evalAt w (S.etaleMap F.h' F.A t)) =
      MvPolynomial.eval (fun i => residueElement (z i)) (reducedSeries (∑ l', S.derivationAction δ (F.A t l') • S.ex (F.h' l'))) := fun t => by
    rw [← reduction_eval (S.isRestricted_linear _ _) (hδi t) hz]
    have hm := hmov _ (fun l' => ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩) F.h' (fun l' => F.hA t l') (F.orth.1 t)
    have hle2 : ‖evalAt z (∑ l', S.derivationAction δ (F.A t l') • S.ex (F.h' l'))‖ ≤ 1 :=
      (norm_eval_le hz _ (S.hasBoundedCoeffs_linear _ _)).trans (supNorm_le zero_le_one (hδi t))
    rw [reduction_eq_iff (het t) hle2, etaleMap, isLinearMap_eval _ _ (fun s => S.restr _) hw,
      isLinearMap_eval _ _ (fun s => S.restr _) hz]
    convert hm using 3
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← S.action_eq δ ⟨F.A t l', S.K'_AA _ (F.hA t l')⟩]
  have e1 := eval_X w l
  rw [C.eq l, isLinearMap_eval _ _ (fun t => S.isRestriction _ _ t) hw] at e1
  rw [← e1, reduction_sum _ _ fun t _ => by
    rw [norm_mul]; nlinarith [C.q1 l t, het t, norm_nonneg (C.q l t), norm_nonneg (evalAt w (S.etaleMap F.h' F.A t))]]
  rw [derivative, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [reduction_mul (C.q1 l t) (het t), hrow t, map_mul, MvPolynomial.eval_C]

theorem operator_one {A : Subfield P} (hA : S.Smallness A) (C : S.CoordinateFrame) (u : Fin m → residue P) (l : Fin m) :
    MvPolynomial.eval u (S.derivative C 1 l) = u l := by
  set F := C.F l
  have hrow : ∀ t, reducedSeries (∑ l', S.derivationAction 1 (F.A t l') • S.ex (F.h' l')) = reducedSeries (S.etaleMap F.h' F.A t) := fun t => by
    rw [etaleMap]; congr 1; refine Finset.sum_congr rfl fun l' _ => ?_
    rw [S.action_one _ (S.K'_AA _ (F.hA t l'))]
  have hi : ∀ t, IsIntegralElement (S.etaleMap F.h' F.A t) := fun t =>
    S.isIntegral_linear hA _ (fun l' => F.hA t l') _ (F.orth.1 t)
  have : S.derivative C 1 l = reducedSeries (X l : MvPowerSeries (Fin m) P) := by
    rw [C.eq l, seriesReduction_sum _ _ (fun t _ => isRestricted_smul _ (S.isRestriction _ _ t))
      (fun t _ => isIntegral_smul (C.q1 l t) (hi t)), derivative]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [seriesReduction_smul (C.q1 l t) (S.isRestriction _ _ t) (hi t), hrow t]
  rw [this, seriesReduction_X, MvPolynomial.eval_X]

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
