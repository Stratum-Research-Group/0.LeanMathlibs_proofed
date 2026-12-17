import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationPreservingExtensions
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e}
  {p : ℕ}

def IsIsometric (P : adjoinParams K a →ₐ[k] Ω) : Prop := ∀ x, ‖P x‖ = ‖(x : Ω)‖

theorem isometric_val : IsIsometric ((adjoinParams K a).val) := fun _ => rfl

theorem IsIsometric.norm_comp_baseInclusion {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) : ∀ x : K, ‖(P.comp (baseInclusion K a)) x‖ = ‖(x : Ω)‖ :=
  fun x => hP _

theorem IsIsometric.preservesValuation_comp {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) : PreservesValuation (normValuation Ω) (P.comp (baseInclusion K a)) :=
  preservesValuation_of_norm_eq hP.norm_comp_baseInclusion

section
variable (Lt : AdjoinedLetters K a FF ℓA Θ Θi)

theorem thetaAct_baseInclusion (b : Bool) {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (f : K) :
    (Lt.Θ' b).act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f :=
  (Lt.hΘ b P s (isIsometricPoint_of_norm_eq hP) hs).1 f

theorem thetaAct_param (b : Bool) {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (i : Fin N) :
    (Lt.Θ' b).act P s ⟨a i, mem_adjoinParams K a i⟩ = P ⟨a i, mem_adjoinParams K a i⟩ :=
  (Lt.hΘ b P s (isIsometricPoint_of_norm_eq hP) hs).2 i _ rfl

theorem isometric_thetaAct (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ThetaPushProperties k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) : IsIsometric ((Lt.Θ' b).act P s) := by
  refine norm_eq_of_close_on_base hG hP (fun f hf => ?_) (thetaAct_param Lt b hP hs)
  rw [thetaAct_baseInclusion Lt b hP hs]
  have hPK : IsIsometricPoint (restrictValuation (normValuation Ω) K) (P.comp (baseInclusion K a)) := isIsometricPoint_of_norm_eq hP.norm_comp_baseInclusion
  cases b
  · exact TH.gr.2 _ s hPK hs f hf
  · exact TH.gr.1 _ s hPK hs f hf

theorem letterAct_baseInclusion (l : Fin nA) {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (f : K) :
    (Lt.A' l).act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) ![s ⟨0, Lt.he⟩] f :=
  (Lt.hA l P s (isIsometricPoint_of_norm_eq hP) hs).1 f

theorem letterAct_param (l : Fin nA) {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (i : Fin N) :
    (Lt.A' l).act P s ⟨a i, mem_adjoinParams K a i⟩ = P ⟨a i, mem_adjoinParams K a i⟩ :=
  (Lt.hA l P s (isIsometricPoint_of_norm_eq hP) hs).2 i _ rfl

theorem isometric_letterAct (hG : IsGaussTuple (normValuation Ω) K.val a 1) (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) (l : Fin nA)
    {P : adjoinParams K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) : IsIsometric ((Lt.A' l).act P s) := by
  refine norm_eq_of_close_on_base hG hP (fun f hf => ?_) (letterAct_param Lt l hP hs)
  rw [letterAct_baseInclusion Lt l hP hs]
  obtain ⟨t, j, h⟩ := hℓ l
  exact h.2.1 _ _ hP.preservesValuation_comp (fun i => by fin_cases i; simpa using hs _) f hf

theorem norm_familyMap_apply (Φ : ParameterFamily K a) (b : Bool) (z : Ω) : ‖(if b then Φ.g else Φ.g.symm) z‖ = ‖z‖ := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have := Φ.iso (Φ.g.symm z)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · simpa using Φ.iso z

theorem familyMap_apply_param (Φ : ParameterFamily K a) (b : Bool) (i : Fin N) : (if b then Φ.g else Φ.g.symm) (a i) = a i := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [AlgEquiv.symm_apply_eq]; exact (Φ.map_param i).symm
  · simpa using Φ.map_param i

theorem familyAct_apply (b : Bool) (t : Fin n) {P : adjoinParams K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinParams K a, j f = P f) (f : adjoinParams K a) :
    (Lt.φ' b t).act P s f = j ((if b then (FF t).g else (FF t).g.symm) f) :=
  Lt.hφ b t P s j hj hjP f

theorem familyAct_param (b : Bool) (t : Fin n) {P : adjoinParams K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinParams K a, j f = P f) (i : Fin N) :
    (Lt.φ' b t).act P s ⟨a i, mem_adjoinParams K a i⟩ = P ⟨a i, mem_adjoinParams K a i⟩ := by
  rw [familyAct_apply Lt b t s j hj hjP]
  change j ((if b then (FF t).g else (FF t).g.symm) (a i)) = _
  rw [familyMap_apply_param, ← hjP]

theorem isometric_familyAct (b : Bool) (t : Fin n) {P : adjoinParams K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinParams K a, j f = P f) : IsIsometric ((Lt.φ' b t).act P s) := fun f => by
  rw [familyAct_apply Lt b t s j hj hjP, hj, norm_familyMap_apply]

end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
