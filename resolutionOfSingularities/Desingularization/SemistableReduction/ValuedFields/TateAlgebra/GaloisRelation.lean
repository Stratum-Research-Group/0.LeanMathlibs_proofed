import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SeparableApproximation
open Polynomial IntermediateField Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

lemma polynomial_of_mem_tateAlgebra {ρ : ℝ} {y : H} (h : AffineSemistableModels.MemTateAlgebra P w ρ y) :
    ∃ c : MvPowerSeries (Fin m) P, IsRestricted c ∧ (∀ I, ‖MvPowerSeries.coeff I c‖ ≤ ρ) ∧
      evalAt w (MvPowerSeries.map P.subtype c) = y := by
  obtain ⟨c0, hc0, hP, rfl⟩ := h
  let c : MvPowerSeries (Fin m) P := fun I => ⟨MvPowerSeries.coeff I c0, (hP I).1⟩
  have hc : MvPowerSeries.map P.subtype c = c0 := by
    ext I; rw [MvPowerSeries.coeff_map]; rfl
  refine ⟨c, fun δ hδ => ?_, fun I => (hP I).2, by rw [hc]⟩
  exact hc0 δ hδ

lemma mem_tateAlgebra_of_polynomial {ρ : ℝ} (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c)
    (hρ : ∀ I, ‖MvPowerSeries.coeff I c‖ ≤ ρ) :
    AffineSemistableModels.MemTateAlgebra P w ρ (evalAt w (MvPowerSeries.map P.subtype c)) :=
  ⟨_, isRestricted_subtype c hc, fun I => by
    rw [MvPowerSeries.coeff_map]; exact ⟨(MvPowerSeries.coeff I c).2, hρ I⟩, rfl⟩

end

def MemGamma {H : Type u} [NormedField H] (P K' : Subfield H) (g : P ≃+* P) : Prop :=
  (∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖) ∧ ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c

lemma galoisRel_trans {H : Type u} [NormedField H] {P K' : Subfield H} {g τ : P ≃+* P}
    (hg : MemGamma P K' g) (hτ : MemGamma P K' τ) : MemGamma P K' (g.trans τ) :=
  ⟨fun c => (hτ.1 (g c)).trans (hg.1 c), fun c hc => by
    show ((τ (g c) : P) : H) = c
    have h2 : g c = c := Subtype.ext (hg.2 c hc)
    rw [h2]; exact hτ.2 c hc⟩

lemma galoisRel_refl {H : Type u} [NormedField H] (P K' : Subfield H) :
    MemGamma P K' (RingEquiv.refl P) := ⟨fun _ => rfl, fun _ _ => rfl⟩

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P K' : Subfield H} {w : Fin m → H} (hG : AffineSemistableModels.GaussLemma P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H))

noncomputable def hatEquiv (g : P ≃+* P) (hg : MemGamma P K' g) : Pc ≃+* Pc :=
  { hatRingHom hG Pc hPc g hg.1 with
    invFun := hat hG Pc hPc g.symm
    left_inv := fun a => completionMap_symm hG Pc hPc g hg.1 a
    right_inv := fun a => by
      have := completionMap_symm hG Pc hPc g.symm (galoisConj_symm g hg.1) a
      rwa [RingEquiv.symm_symm] at this }

lemma extendedMap_apply (g : P ≃+* P) (hg : MemGamma P K' g) (a : Pc) :
    hatEquiv hG Pc hPc g hg a = hat hG Pc hPc g a := rfl

lemma extendedMap_tateAlgebra (g : P ≃+* P) (hg : MemGamma P K' g) (c : MvPowerSeries (Fin m) P) (hc : IsRestricted c) :
    hatEquiv hG Pc hPc g hg ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc c hc⟩ =
      ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc _ (isRestricted_twist g hg.1 c hc)⟩ :=
  completionMap_tateAlgebra hG Pc hPc g hg.1 c hc

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields
