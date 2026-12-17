import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EvaluationUnderRingEquiv
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DeckTransformations
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma evalAt_comp_eq_evalAt_ev {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ a) f := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_comp hτ ha hf

lemma inD_ev {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ a) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.inOpenUnitPolydisc_evalTsum hτ ha

lemma isBdd_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.exists_isAdmissibleSubst_radius_lt_one hτ (a := 0) (fun m => by simp)
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le hf

lemma norm_ev_sub_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ) {ρ : ℝ} (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ)
    {z : Fin j → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (m : Fin j) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ z m - z m‖ ≤ ρ := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun l => (hz l).le) _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m))
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at h
  exact h.trans (hdisp m)

lemma exists_inverse_ev {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) :
    ∃ τi : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τi ∧ (∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) = x) ∧
      ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) = x := by
  obtain ⟨τi, hτi, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  refine ⟨τi, hτi, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← ev_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi) hx]; simp only [h1]; exact ev_X
  · rw [← ev_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi) (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hx]; simp only [h2]; exact ev_X

variable {k : Type u} [Field k] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
  (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m))
  (hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β' m) = map (g : Q →+* Q) (β m))
include hg hτ hβ hβ' hconj

lemma evalAt_ev_eq_ringEquiv_evalAt {w : Fin j → Q} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ w) (β' m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g.symm (w l)) (β m)) := by
  rw [← evalAt_comp_eq_evalAt_ev (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hw (hβ' m), hconj, evalAt_map_ringEquiv g hg hw (hβ m)]

include hQ

theorem exists_deck_of_conj_deck {δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ' : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ') (hd' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β' m) = β' m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) :
    ∃ κ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne κ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp κ (β m) = β m) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (κ m - X m) ≤ ρ) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ' m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g : Q →+* Q) (κ a)) (τ m) := by
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_ev hτ
  have hτ1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hgs := norm_ringEquiv_symm_apply g hg
  set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ' a) with hGdef
  have hG : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne G := isIntegral_comp hτ1 hδ'
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (τi m) with hFdef
  have hF : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne F := isIntegral_comp hG hτi1
  set κ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map (g.symm : Q →+* Q) (F m) with hκdef
  have hκ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne κ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_map _ hgs hF
  have evF : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple F y = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ y)) := fun y hy => by
    rw [ev_comp hG hτi1 hy, ev_comp hτ1 hδ' hy]
  have key : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple κ x m)) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ fun l => g (x l))) :=
    fun x hx => by
      have h1 := ev_map_ringEquiv g.symm hgs hF hx
      rw [← evF _ (inD_ringEquiv_apply g hg hx)]
      funext m
      have h2 := congrFun h1 m
      simp only [RingEquiv.symm_symm] at h2
      show g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g.symm : Q →+* Q) (F a)) x m) = _
      rw [h2, RingEquiv.apply_symm_apply]
  have hgx : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (x l) := fun x hx => inD_ringEquiv_apply g hg hx
  refine ⟨κ, hκ, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (isBdd_comp hκ (hβ m)) (hβ m) fun x hx => ?_
    rw [evalAt_comp_eq_evalAt_ev hκ hx (hβ m)]
    apply g.injective
    have hw := inD_ringEquiv_apply g hg (inD_ev hκ hx)
    have e1 := evalAt_ev_eq_ringEquiv_evalAt g hg hτ hβ hβ' hconj hw m
    simp only [RingEquiv.symm_apply_apply] at e1
    rw [← e1, key x hx, hr _ (inD_ev hδ' (inD_ev hτ1 (hgx x hx)))]
    rw [← evalAt_comp_eq_evalAt_ev hδ' (inD_ev hτ1 (hgx x hx)) (hβ' m), hd' m,
      evalAt_ev_eq_ringEquiv_evalAt g hg hτ hβ hβ' hconj (hgx x hx) m]
    simp
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.supNorm_le_of_forall_norm_evalTsum_le hQ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hκ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) fun x hx => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (hκ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, ← hg, map_sub]
    have e1 := congrFun (key x hx) m
    rw [show g (Desingularization.NonarchimedeanAnalysis.evalTsum x (κ m)) = g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple κ x m) from rfl, e1]
    set z := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ fun l => g (x l) with hz
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inD_ev hτ1 (hgx x hx)
    have e2 : (fun l => g (x l)) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi z := (hl _ (hgx x hx)).symm
    rw [show g (x m) = (fun l => g (x l)) m from rfl, e2]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτi1 hzD (inD_ev hδ' hzD) hρ0 (norm_ev_sub_le hδ' hdisp hzD) m
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (isBdd_comp hτ1 (hδ'.hasBoundedCoeffs m))
      (isBdd_comp (isIntegral_map_ringEquiv g hg hκ) (hτ1.hasBoundedCoeffs m)) fun x hx => ?_
    rw [evalAt_comp_eq_evalAt_ev hτ1 hx (hδ'.hasBoundedCoeffs m), evalAt_comp_eq_evalAt_ev (isIntegral_map_ringEquiv g hg hκ) hx (hτ1.hasBoundedCoeffs m)]
    have e1 := ev_map_ringEquiv g hg hκ hx
    have e2 := key _ (inD_ringEquiv_symm_apply g hg hx)
    simp only [RingEquiv.apply_symm_apply] at e2
    have : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (κ a)) x = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x)) := by
      rw [e1, ← e2]
    rw [this]
    show Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) m = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x))) m
    rw [hr _ (inD_ev hδ' (inD_ev hτ1 hx))]

theorem exists_conj_deck_of_deck {κ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hκ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne κ) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp κ (β m) = β m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (κ m - X m) ≤ ρ) :
    ∃ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ' ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β' m) = β' m) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ' m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g : Q →+* Q) (κ a)) (τ m) := by
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_ev hτ
  have hτ1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hgs := norm_ringEquiv_symm_apply g hg
  set gκ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => map (g : Q →+* Q) (κ a) with hgκ
  have hgκ1 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne gκ := isIntegral_map_ringEquiv g hg hκ
  set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (gκ a) with hGdef
  have hG : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne G := isIntegral_comp hτi1 hgκ1
  set δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (τ m) with hδdef
  have hδ' : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ' := isIntegral_comp hG hτ1
  have evδ : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' x = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x)) := fun x hx => by
    rw [ev_comp hG hτ1 hx, ev_comp hτi1 hgκ1 hx]
  have evgκ : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ y = fun m => g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple κ (fun l => g.symm (y l)) m) :=
    fun y hy => ev_map_ringEquiv g hg hκ hy
  refine ⟨δ', hδ', fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (isBdd_comp hδ' (hβ' m)) (hβ' m) fun x hx => ?_
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) := inD_ev hτi1 hx
    have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x l) := inD_ringEquiv_symm_apply g hg hy
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x)) := inD_ev hgκ1 hy
    rw [evalAt_comp_eq_evalAt_ev hδ' hx (hβ' m), evδ x hx, evalAt_ev_eq_ringEquiv_evalAt g hg hτ hβ hβ' hconj hw m, evgκ _ hy]
    simp only [RingEquiv.symm_apply_apply]
    rw [← evalAt_comp_eq_evalAt_ev hκ hu (hβ m), hd m]
    conv_rhs => rw [← hr x hx]
    rw [evalAt_ev_eq_ringEquiv_evalAt g hg hτ hβ hβ' hconj hy m]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.supNorm_le_of_forall_norm_evalTsum_le hQ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ'.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) fun x hx => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (hδ'.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) := inD_ev hτi1 hx
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x)) := inD_ev hgκ1 hy
    rw [show Desingularization.NonarchimedeanAnalysis.evalTsum x (δ' m) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' x m from rfl, evδ x hx]
    conv_lhs => rw [show x m = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) m from (congrFun (hr x hx) m).symm]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτ1 hy hw hρ0 (fun l => ?_) m
    rw [evgκ _ hy]
    have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x l) := inD_ringEquiv_symm_apply g hg hy
    have := norm_ev_sub_le hκ hdisp hu l
    rw [← hg, map_sub, RingEquiv.apply_symm_apply] at this
    exact this
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (isBdd_comp hτ1 (hδ'.hasBoundedCoeffs m))
      (isBdd_comp hgκ1 (hτ1.hasBoundedCoeffs m)) fun x hx => ?_
    rw [evalAt_comp_eq_evalAt_ev hτ1 hx (hδ'.hasBoundedCoeffs m), evalAt_comp_eq_evalAt_ev hgκ1 hx (hτ1.hasBoundedCoeffs m)]
    show Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) m = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ x) m
    rw [evδ _ (inD_ev hτ1 hx), hl x hx]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.DeckTransformations
