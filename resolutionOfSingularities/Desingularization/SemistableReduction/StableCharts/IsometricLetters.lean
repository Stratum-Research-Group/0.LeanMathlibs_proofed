import Desingularization.SemistableReduction.StableCharts.OverValuationNorms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

def IsIsometric (P : adjoinTuple K a →ₐ[k] Ω) : Prop := ∀ x, ‖P x‖ = ‖(x : Ω)‖

theorem isIsometric_val : IsIsometric ((adjoinTuple K a).val) := fun _ => rfl

theorem IsIsometric.norm_comp_inclusionAdjoin {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) : ∀ x : K, ‖(P.comp (inclusionAdjoin K a)) x‖ = ‖(x : Ω)‖ :=
  fun x => hP _

theorem IsIsometric.isOverValuation_comp_inclusionAdjoin {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) : IsOverValuation (normValuation Ω) (P.comp (inclusionAdjoin K a)) :=
  isOverValuation_of_norm_eq hP.norm_comp_inclusionAdjoin

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem thetaLetter_act_inclusionAdjoin (b : Bool) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (f : K) :
    (Lt.Θ' b).act P s (inclusionAdjoin K a f) = (if b then Θ else Θi).act (P.comp (inclusionAdjoin K a)) s f :=
  (Lt.hΘ b P s (isPointOverValuation_of_norm_eq hP) hs).1 f

theorem thetaLetter_act_tuple (b : Bool) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (i : Fin N) :
    (Lt.Θ' b).act P s ⟨a i, apply_mem_adjoinTuple K a i⟩ = P ⟨a i, apply_mem_adjoinTuple K a i⟩ :=
  (Lt.hΘ b P s (isPointOverValuation_of_norm_eq hP) hs).2 i _ rfl

theorem isIsometric_thetaLetter_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushAxioms k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) : IsIsometric ((Lt.Θ' b).act P s) := by
  refine norm_eq_of_close_isometric_of_eq_on_tuple hG hP (fun f hf => ?_) (thetaLetter_act_tuple Lt b hP hs)
  rw [thetaLetter_act_inclusionAdjoin Lt b hP hs]
  have hPK : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) (P.comp (inclusionAdjoin K a)) := isPointOverValuation_of_norm_eq hP.norm_comp_inclusionAdjoin
  cases b
  · exact TH.gr.2 _ s hPK hs f hf
  · exact TH.gr.1 _ s hPK hs f hf

theorem extraLetter_act_inclusionAdjoin (l : Fin nA) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (f : K) :
    (Lt.A' l).act P s (inclusionAdjoin K a f) = (ℓA l).act (P.comp (inclusionAdjoin K a)) ![s ⟨0, Lt.he⟩] f :=
  (Lt.hA l P s (isPointOverValuation_of_norm_eq hP) hs).1 f

theorem extraLetter_act_tuple (l : Fin nA) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (i : Fin N) :
    (Lt.A' l).act P s ⟨a i, apply_mem_adjoinTuple K a i⟩ = P ⟨a i, apply_mem_adjoinTuple K a i⟩ :=
  (Lt.hA l P s (isPointOverValuation_of_norm_eq hP) hs).2 i _ rfl

theorem isIsometric_extraLetter_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) (l : Fin nA)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) : IsIsometric ((Lt.A' l).act P s) := by
  refine norm_eq_of_close_isometric_of_eq_on_tuple hG hP (fun f hf => ?_) (extraLetter_act_tuple Lt l hP hs)
  rw [extraLetter_act_inclusionAdjoin Lt l hP hs]
  obtain ⟨t, j, h⟩ := hℓ l
  exact h.2.1 _ _ hP.isOverValuation_comp_inclusionAdjoin (fun i => by fin_cases i; simpa using hs _) f hf

theorem norm_toAlgEquiv_or_symm_apply (Φ : IsometricFamily K a) (b : Bool) (z : Ω) : ‖(if b then Φ.g else Φ.g.symm) z‖ = ‖z‖ := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have h := Φ.iso (Φ.g.symm z)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  · simpa using Φ.iso z

theorem toAlgEquiv_or_symm_apply_tuple (Φ : IsometricFamily K a) (b : Bool) (i : Fin N) : (if b then Φ.g else Φ.g.symm) (a i) = a i := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [AlgEquiv.symm_apply_eq]
    exact (Φ.apply_param i).symm
  · simpa using Φ.apply_param i

theorem familyLetter_act_apply (b : Bool) (t : Fin n) {P : adjoinTuple K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinTuple K a, j f = P f) (f : adjoinTuple K a) :
    (Lt.φ' b t).act P s f = j ((if b then (FF t).g else (FF t).g.symm) f) :=
  Lt.hφ b t P s j hj hjP f

theorem familyLetter_act_tuple (b : Bool) (t : Fin n) {P : adjoinTuple K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinTuple K a, j f = P f) (i : Fin N) :
    (Lt.φ' b t).act P s ⟨a i, apply_mem_adjoinTuple K a i⟩ = P ⟨a i, apply_mem_adjoinTuple K a i⟩ := by
  rw [familyLetter_act_apply Lt b t s j hj hjP]
  change j ((if b then (FF t).g else (FF t).g.symm) (a i)) = _
  rw [toAlgEquiv_or_symm_apply_tuple, ← hjP]

theorem isIsometric_familyLetter_act (b : Bool) (t : Fin n) {P : adjoinTuple K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinTuple K a, j f = P f) : IsIsometric ((Lt.φ' b t).act P s) := fun f => by
  rw [familyLetter_act_apply Lt b t s j hj hjP, hj, norm_toAlgEquiv_or_symm_apply]

end

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
