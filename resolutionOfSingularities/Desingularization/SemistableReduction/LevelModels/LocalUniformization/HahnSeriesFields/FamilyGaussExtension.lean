import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TorusAction
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
universe u
variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem range_append {M : ℕ} (c : Fin M → Ω) : range (Fin.append a c) = range a ∪ range c := by
  ext z
  simp only [mem_range, mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simp⟩
    | right j => exact Or.inr ⟨j, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd M i, by simp⟩
    · exact ⟨Fin.natAdd N j, by simp⟩

theorem adjoinParams_append {M : ℕ} (c : Fin M → Ω) : adjoinParams K (Fin.append a c) = adjoinParams (adjoinParams K c) a := by
  show K ⊔ adjoin k (range (Fin.append a c)) = (K ⊔ adjoin k (range c)) ⊔ adjoin k (range a)
  rw [range_append, adjoin_union, ← sup_assoc, sup_right_comm]

def castAddAppendIndex (N M : ℕ) : Fin (N + N) → Fin ((N + M) + (N + M)) :=
  Fin.append (fun i => Fin.castAdd (N + M) (Fin.castAdd M i))
    (fun i => Fin.natAdd (N + M) (Fin.castAdd M i))

theorem castAddAppendIndex_injective (N M : ℕ) : Function.Injective (castAddAppendIndex N M) := by
  refine Fin.append_injective_iff.2 ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · simpa [Fin.ext_iff] using h
  · simpa [Fin.ext_iff] using h
  · rw [Fin.ext_iff] at h; simp at h; omega

theorem hasGroupLaw_append {M : ℕ} {c : Fin M → Ω} (Φ : ParameterFamily K a) (Φ'' : ParameterFamily K (Fin.append a c))
    (h1 : ∀ f ∈ K, Φ''.g f = Φ.g f) (hP : Φ.HasGroupLaw) : Φ''.HasGroupLaw := by
  obtain ⟨c₀, hc₀, hlaw⟩ := hP
  refine ⟨Fin.append c₀ 0, fun t => ?_, fun a' a'' hG Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  · induction t using Fin.addCases with
    | left i => simpa using hc₀ i
    | right j => simp
  have hG2 : IsGaussTuple (normValuation Ω) K.val (Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M)) 1 := by
    have := isGaussTuple_comp_of_injective hG (castAddAppendIndex_injective N M)
    have e : Fin.append a' a'' ∘ castAddAppendIndex N M = Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M) := by
      funext t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [castAddAppendIndex, Function.comp_apply, Fin.append_left]
      · simp only [castAddAppendIndex, Function.comp_apply, Fin.append_right]
    rw [e] at this
    exact this
  have res : ∀ (a₁ : Fin (N + M) → Ω) (Q Q' : K →ₐ[k] Ω), Φ''.IsTranslate true a₁ Q Q' →
      Φ.IsTranslate true (a₁ ∘ Fin.castAdd M) Q Q' := by
    rintro a₁ Q Q' ⟨j, hj, hjK, hja, hQ⟩
    refine ⟨j, hj, hjK, fun i => ?_, fun f => ?_⟩
    · have := hja (Fin.castAdd M i); simpa using this
    · have := hQ f
      simp only [↓reduceIte] at this ⊢
      rw [this, h1 f f.2]
  have h3 := res _ _ _ hQ₃
  have e3 : ((fun t => a' t + a'' t + ((Fin.append c₀ 0 t : K) : Ω) * a' t * a'' t) ∘ Fin.castAdd M) =
      fun i => (a' ∘ Fin.castAdd M) i + (a'' ∘ Fin.castAdd M) i + (c₀ i : Ω) *
        (a' ∘ Fin.castAdd M) i * (a'' ∘ Fin.castAdd M) i := by
    funext i; simp
  rw [e3] at h3
  exact hlaw _ _ hG2 Q₁ Q₂ Q₃ (res _ _ _ hQ₁) (res _ _ _ hQ₂) h3

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

theorem familiesExtendToGaussExtensions (k Ω : Type u) [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : FamiliesExtendToGaussExtensions k Ω := by
  intro hB K N a hKf ha
  have hT : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground
  have hH : HenselianValuations.HenselizationIsImmediateField k Ω (normValuation Ω) := HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hT
  have := hKf
  have hK : Algebra.trdeg k K < Cardinal.aleph0 := trdeg_lt_aleph0 k K
  refine ⟨fun m b r hr hb => ⟨isGaussTuple_swap ha hb, fun Φ => exists_extend_parameterFamily_to_adjoinParams hB hH hK hr hb Φ,
    fun i hN => exists_isTorusAction_hasGroupLaw hB hK hr hb ha i hN⟩, fun M c hc Φ => ?_⟩
  have h11 : (1 : Fin (N + M) → ℝ≥0) = Fin.append (fun _ => (1 : ℝ≥0)) (fun _ => 1) := by
    funext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;> simp
  rw [h11] at hc
  have hcKa : IsGaussTuple (normValuation Ω) (adjoinParams K a).val c (fun _ => 1) := isGaussTuple_sup_adjoin_of_append hc
  obtain ⟨Φ', h1, h2, -, -⟩ := exists_extend_parameterFamily_to_adjoinParams hB hH hK (fun _ => one_pos) hcKa Φ
  have hKh : ∀ f ∈ K, f ∈ henselization (normValuation Ω) (adjoinParams K a) := fun f hf => (hH _).2.1 (mem_sup_adjoin_range_of_mem K a hf)
  let Φ'' : ParameterFamily K (Fin.append a c) := ⟨Φ'.g, Φ'.iso, fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · rw [Fin.append_left]; exact Φ'.map_param i
      · rw [Fin.append_right]; exact h2 j, by rw [adjoinParams_append]; exact Φ'.hens_eq⟩
  refine ⟨Φ'', h1, fun hP => hasGroupLaw_append Φ Φ'' (fun f hf => h1 f (hKh f hf)) hP,
    fun hT' f hf hf0 => ?_⟩
  change ‖Φ'.g f - f‖ < ‖f‖
  rw [h1 f (hKh f hf)]; exact hT' f hf hf0

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
