import Desingularization.LogResolution.PurelyInseparableApproximation.SeparableApproximation
open Polynomial IntermediateField Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

lemma exists_isRestricted_of_memTateAlgebra {ρ : ℝ} {y : H} (h : DeckTransformations.MemTateAlgebra P w ρ y) :
    ∃ c : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖MvPowerSeries.coeff I c‖ ≤ ρ) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c) = y := by
  obtain ⟨c0, hc0, hP, rfl⟩ := h
  let c : MvPowerSeries (Fin m) P := fun I => ⟨MvPowerSeries.coeff I c0, (hP I).1⟩
  have hc : MvPowerSeries.map P.subtype c = c0 := by
    ext I
    rw [MvPowerSeries.coeff_map]
    rfl
  refine ⟨c, fun δ hδ => ?_, fun I => (hP I).2, by rw [hc]⟩
  exact hc0 δ hδ

lemma memTateAlgebra_evalTsum_of_norm_coeff_le {ρ : ℝ} (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hρ : ∀ I, ‖MvPowerSeries.coeff I c‖ ≤ ρ) :
    DeckTransformations.MemTateAlgebra P w ρ (Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c)) :=
  ⟨_, isRestricted_map_subtype c hc, fun I => by
    rw [MvPowerSeries.coeff_map]
    exact ⟨(MvPowerSeries.coeff I c).2, hρ I⟩, rfl⟩

end

def IsIsometricFixing {H : Type u} [NormedField H] (P K' : Subfield H) (g : P ≃+* P) : Prop :=
  (∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖) ∧ ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c

lemma isIsometricFixing_trans {H : Type u} [NormedField H] {P K' : Subfield H} {g τ : P ≃+* P}
    (hg : IsIsometricFixing P K' g) (hτ : IsIsometricFixing P K' τ) : IsIsometricFixing P K' (g.trans τ) :=
  ⟨fun c => (hτ.1 (g c)).trans (hg.1 c), fun c hc => by
    show ((τ (g c) : P) : H) = c
    have h1 : ((g c : P) : H) = c := hg.2 c hc
    have h2 : g c = c := Subtype.ext h1
    rw [h2]
    exact hτ.2 c hc⟩

lemma isIsometricFixing_refl {H : Type u} [NormedField H] (P K' : Subfield H) :
    IsIsometricFixing P K' (RingEquiv.refl P) := ⟨fun _ => rfl, fun _ _ => rfl⟩

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P K' : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

noncomputable def closureExtensionEquiv (g : P ≃+* P) (hg : IsIsometricFixing P K' g) : Pc ≃+* Pc :=
  { closureExtensionRingHom hG Pc hPc g hg.1 with
    invFun := closureExtension hG Pc hPc g.symm
    left_inv := fun a => closureExtension_symm_closureExtension hG Pc hPc g hg.1 a
    right_inv := fun a => by
      have := closureExtension_symm_closureExtension hG Pc hPc g.symm (norm_symm_apply_eq g hg.1) a
      rwa [RingEquiv.symm_symm] at this }

lemma closureExtensionEquiv_apply (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (a : Pc) :
    closureExtensionEquiv hG Pc hPc g hg a = closureExtension hG Pc hPc g a := rfl

lemma closureExtensionEquiv_evalTsum (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    closureExtensionEquiv hG Pc hPc g hg ⟨_, evalTsum_map_subtype_mem hG Pc hPc c hc⟩ =
      ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg.1 c hc)⟩ :=
  closureExtension_evalTsum hG Pc hPc g hg.1 c hc

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation
