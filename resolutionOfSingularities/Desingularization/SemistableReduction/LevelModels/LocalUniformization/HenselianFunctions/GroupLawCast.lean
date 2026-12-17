import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartCast
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem castField_hasGroupLaw_iff {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) :
    (CastFamily.castField h Φ).HasGroupLaw ↔ Φ.HasGroupLaw := by subst h; rfl

theorem castField_isTorusAction_iff {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a)
    {j : ℕ} (K₀ : IntermediateField k Ω) (T : Fin j → Ω) (i : Fin j) :
    (CastFamily.castField h Φ).IsTorusAction K₀ T i ↔ Φ.IsTorusAction K₀ T i := by subst h; rfl

theorem isTorusAction_append_natAdd {K L : IntermediateField k Ω} {N p q : ℕ} {a : Fin N → Ω} {x : Fin p → Ω} {y : Fin q → Ω}
    (Ψ : ParameterFamily L a) (i0 : Fin q) (h : Ψ.IsTorusAction (adjoinParams K x) y i0) : Ψ.IsTorusAction K (Fin.append x y) (Fin.natAdd p i0) := by
  obtain ⟨l, hK, hy⟩ := h
  refine ⟨l, fun f hf => hK f (mem_adjoinParams_of_mem K x hf), fun i' => ?_⟩
  refine Fin.addCases (fun i1 => ?_) (fun i1 => ?_) i'
  · have hne : Fin.castAdd q i1 ≠ Fin.natAdd p i0 := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    rw [if_neg hne, Fin.append_left]
    exact hK _ (apply_mem_adjoinParams K x i1)
  · rw [Fin.append_right, hy i1]
    by_cases he : i1 = i0
    · subst he; simp
    · have : Fin.natAdd p i1 ≠ Fin.natAdd p i0 := fun h' => he (by simpa using h')
      rw [if_neg he, if_neg this]

theorem isTorusAction_append_castAdd {K L : IntermediateField k Ω} {N p q : ℕ} {a : Fin N → Ω} {x : Fin p → Ω} {y : Fin q → Ω}
    (Ψ : ParameterFamily L a) (g : Ω ≃ₐ[k] Ω) {i0 : Fin p}
    (h : ∃ l, (∀ f ∈ K, g f = f) ∧ ∀ i', g (x i') = if i' = i0 then x i' * (1 + a l) else x i')
    (hag : ∀ f ∈ adjoinParams K x, Ψ.g f = g f) (hy : ∀ i, Ψ.g (y i) = y i) :
    Ψ.IsTorusAction K (Fin.append x y) (Fin.castAdd q i0) := by
  obtain ⟨l, hK, hx⟩ := h
  refine ⟨l, fun f hf => (hag f (mem_adjoinParams_of_mem K x hf)).trans (hK f hf), fun i' => ?_⟩
  refine Fin.addCases (fun i1 => ?_) (fun i1 => ?_) i'
  · rw [Fin.append_left, hag _ (apply_mem_adjoinParams K x i1), hx i1]
    by_cases he : i1 = i0
    · subst he; simp
    · have : Fin.castAdd q i1 ≠ Fin.castAdd q i0 := fun h' => he (by simpa using h')
      rw [if_neg he, if_neg this]
  · have hne : Fin.natAdd p i1 ≠ Fin.castAdd q i0 := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    rw [if_neg hne, Fin.append_right, hy i1]

section
variable {L : IntermediateField k Ω}

theorem toPowerSeries_eq_C_of_coeff (A : FormalFlow L) {f : L} (h : ∀ e, A.coeff e f = if e = 0 then (f : Ω) else 0) :
    A.τ f = PowerSeries.C f := by
  ext e
  have := h e
  simp only [FormalFlow.coeff, seriesCoeff] at this
  rw [PowerSeries.coeff_C]
  split_ifs with he
  · exact this.trans (if_pos he)
  · exact this.trans (by rw [if_neg he]; rfl)

theorem isContractiveOnDisc_iff_norm_coeff_mul_pow_le (A : FormalFlow L) (t : ℝ≥0) :
    A.IsContractiveOnDisc t ↔ ∀ (f : L) (e : ℕ), ‖((PowerSeries.coeff e (A.τ f) : L) : Ω)‖ * (t : ℝ) ^ e ≤ ‖(f : Ω)‖ := by
  constructor
  · intro h f e
    have := h f e
    exact_mod_cast this
  · intro h f e
    have := h f e
    exact_mod_cast this

theorem coeff_eq_of_isExtendedBy {A : FormalFlow L} {L' : IntermediateField k Ω} {h : L ≤ L'} {Z : Set Ω} {A' : FormalFlow L'}
    (hA : A.IsExtendedBy h Z A') (f : L) (f' : L') (hf : (f' : Ω) = f) (e : ℕ) : A'.coeff e f' = A.coeff e f := by
  have : f' = inclusion h f := Subtype.ext hf
  subst this; exact hA.2.1 f e

theorem exists_isFlowFamily_hasGroupLaw [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hAx : FormalFlowRadiusProperties k Ω)
    (A : FormalFlow L) {N : ℕ} (a : Fin N → Ω) (j : Fin N) (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (z : Ω) (hzL : z ∈ L)
    (hfix : ∀ f : L, (f : Ω) = z → A.τ f = PowerSeries.C f) (hz : ‖z‖₊ ≤ A.radius) :
    ∃ Φ : ParameterFamily L a, IsFlowFamily A z j Φ ∧ Φ.HasGroupLaw := by
  obtain ⟨Φ, h1, h2, -⟩ := (hAx hB L A).2.2.2.2.2 N a z j hGa ⟨⟨z, hzL⟩, rfl, hfix _ rfl⟩ hz
  exact ⟨Φ, h1, h2⟩

end
end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
