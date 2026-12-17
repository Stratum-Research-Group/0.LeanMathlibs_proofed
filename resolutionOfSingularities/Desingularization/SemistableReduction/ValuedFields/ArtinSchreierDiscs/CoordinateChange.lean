import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.WittSeriesTower
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InverseBaseChange
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientMap
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SupNormOfMaps
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma coordChange_symm_bijective {g : P ≃+* P} (hg : iso g) : iso g.symm := fun x => by
  have := hg (g.symm x); rw [RingEquiv.apply_symm_apply] at this; exact this.symm

lemma coordChange_maximalIdeal (g : P ≃+* P) (f : series j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma coordChange_mem_domain {g : P ≃+* P} (hg : iso g) {a : Fin j → P} (ha : IsInDomain a) : IsInDomain fun l => g (a l) :=
  fun l => by rw [hg]; exact ha l

lemma coordChange_radius {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {a : Fin j → P} (ha : IsInDomain a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ τ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ₁, h01, h11, a₁⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ₂, h02, h12, a₂⟩ := exists_radius ha
  exact ⟨max ρ₁ ρ₂, le_max_of_le_left h01, max_lt h11 h12, isAdmissible_mono a₁ (le_max_left _ _),
    fun m => (a₂ m).trans (le_max_right _ _)⟩

lemma coordChange_eval {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {a : Fin j → P} (ha : IsInDomain a) {f : series j P}
    (hf : IsBounded f) : evalAt a (comparison τ f) = evalAt (fun m => evalAt a (τ m)) f := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := coordChange_radius hτ ha
  exact evalAt_comp hA h0 h1 hρ hf

theorem preserves_point {g : P ≃+* P} (hg : iso g) {τ τ' w : Fin j → series j P} (hτ : IsAutomorphism τ) (hτ' : IsAutomorphism τ')
    (hw : ∀ m, IntegralityCondition (w m) ∧ constantCoeff (w m) = 0)
    (h : ∀ m, comparison τ (w m) = subst (fun l => map (g : P →+* P) (w l)) (τ' m))
    {a₀ a : Fin j → P} (ha₀ : IsInDomain a₀) (ha : IsInDomain a)
    (hτa : ∀ m, evalAt (fun l => g (a₀ l)) (τ m) = a m) :
    ∀ m, evalAt (fun l => g (evalAt a₀ (w l))) (τ' m) = evalAt a (w m) := by
  intro m
  have hg' : iso (g : P →+* P) := fun x => hg x
  have hga := coordChange_mem_domain hg ha₀
  have e1 := coordChange_eval hτ hga (f := w m) ⟨1, (hw m).1⟩
  simp only [hτa] at e1
  rw [h m] at e1
  rw [← e1, JacobianInverse.evalAt_subst (fun l => galoisMap_wittSeries hg' hw l) hga ⟨1, (hτ'.1 m).1⟩]
  congr 1; funext l
  exact (FiberExtension.evalAt_map (g : P →+* P) hg' ha₀ ⟨1, (hw l).1⟩).symm

lemma coordChange_symm_apply {τ σ : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ) (hστ : ∀ m, comparison σ (τ m) = X m)
    {f : series j P} (hf : IsBounded f) : comparison σ (comparison τ f) = f := by
  obtain ⟨ρ, h0, h1, a, b, -⟩ := admissible_three hτ hσ hτ
  rw [comp_comp b a h0 h1 hf, funext hστ, comp_X_eq_self]

lemma coordChange_conj {g : P ≃+* P} (hg : iso g) {σ : Fin j → series j P} (hσ : IsAutomorphism σ) {f : series j P}
    (hf : IsBounded f) : comparison (fun m => map (g.symm : P →+* P) (σ m)) f =
      map (g.symm : P →+* P) (comparison σ (map (g : P →+* P) f)) := by
  have hgs : iso (g.symm : P →+* P) := fun x => coordChange_symm_bijective hg x
  have hg' : iso (g : P →+* P) := fun x => hg x
  obtain ⟨ρ, h0, h1, a⟩ := isAdmissible_of_isAutomorphism hσ
  rw [QuotientAdmissibility.map_comp _ hgs a h0 h1 (QuotientAdmissibility.isBounded_map _ hg' hf), coordChange_maximalIdeal]

theorem preserves_inv {p : ℕ} {T : Twist j P} {β : Fin j → series j P} (hβ : ∀ m, IsBounded (β m)) {g : P ≃+* P}
    {τ : Fin j → series j P} (hK : T.IsInvariant p β g τ)
    (hW : ∀ i m, IntegralityCondition (T.invariantDomain p i m) ∧ constantCoeff (T.invariantDomain p i m) = 0) :
    ∃ τ₂, T.IsInvariant p β g.symm τ₂ ∧ ∀ a₀ a : Fin j → P, IsInDomain a₀ → IsInDomain a →
      (∀ m, evalAt (fun l => g (a₀ l)) (τ m) = a m) →
      ∀ m, evalAt (fun l => g.symm (a l)) (τ₂ m) = a₀ m := by
  obtain ⟨hg, hτ, hβτ, hlev⟩ := hK
  have hgs : iso (g.symm : P →+* P) := fun x => coordChange_symm_bijective hg x
  have hg' : iso (g : P →+* P) := fun x => hg x
  obtain ⟨σ, hσ, hτσ, hστ⟩ := isAutomorphism_inv hτ
  refine ⟨fun m => map (g.symm : P →+* P) (σ m), ⟨coordChange_symm_bijective hg, QuotientAdmissibility.isAutomorphism_map _ hgs hσ,
    fun m => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [coordChange_conj hg hσ (hβ m), ← hβτ m, coordChange_symm_apply hτ hσ hστ (hβ m)]
  · obtain ⟨τ', hτ', h⟩ := hlev i hi
    obtain ⟨σ', hσ', hτσ', -⟩ := isAutomorphism_inv hτ'
    refine ⟨fun m => map (g.symm : P →+* P) (σ' m), QuotientAdmissibility.isAutomorphism_map _ hgs hσ', fun m => ?_⟩
    obtain ⟨ρ, h0, h1, aτ, aσ, aτ'⟩ := admissible_three hτ hσ hτ'
    have hWg := galoisMap_wittSeries hg' (hW i)
    have hWs := galoisMap_wittSeries hgs (hW i)
    have hσ'B : IsBounded (σ' m) := ⟨1, (hσ'.1 m).1⟩
    rw [coordChange_conj hg hσ ⟨1, (hW i m).1⟩, ← comp_eq_subst (fun l => (hWs l).2),
      ← QuotientAdmissibility.map_comp _ hgs (admissible_zero (hW i) h0) h0 h1 hσ'B]
    congr 1
    set V : Fin j → series j P := fun l => comparison σ (map (g : P →+* P) (T.invariantDomain p i l)) with hV
    have aV : IsAdmissible ρ V := isAdmissible_comp aσ (admissible_zero hWg h0) h0 h1.le
    have c1 : ∀ l, T.invariantDomain p i l = comparison V (τ' l) := fun l => by
      rw [← coordChange_symm_apply hτ hσ hστ ⟨1, (hW i l).1⟩, h l, ← comp_eq_subst (fun l => (hWg l).2),
        comp_comp aσ (admissible_zero hWg h0) h0 h1 ⟨1, (hτ'.1 l).1⟩]
    have c2 : T.invariantDomain p i = fun l => comparison V (τ' l) := funext c1
    conv_rhs => rw [c2]
    rw [← comp_comp aV aτ' h0 h1 hσ'B, hτσ', comp_X]
  · intro a₀ a ha₀ ha hτa m
    show evalAt (fun l => (g.symm : P →+* P) (a l)) (map (g.symm : P →+* P) (σ m)) = a₀ m
    rw [FiberExtension.evalAt_map (g.symm : P →+* P) hgs ha ⟨1, (hσ.1 m).1⟩]
    have e : a = fun m => evalAt (fun l => g (a₀ l)) (τ m) := funext fun m => (hτa m).symm
    rw [e, ← coordChange_eval hτ (coordChange_mem_domain hg ha₀) ⟨1, (hσ.1 m).1⟩, hτσ, eval_X]
    simp

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
