import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.TorusActionAdjoin
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
universe u
variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
variable {κg : Subfield Ω}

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

theorem adjoinTuple_append {M : ℕ} (c : Fin M → Ω) : adjoinTuple K (Fin.append a c) = adjoinTuple (adjoinTuple K c) a := by
  show K ⊔ adjoin k (range (Fin.append a c)) = (K ⊔ adjoin k (range c)) ⊔ adjoin k (range a)
  rw [range_append, adjoin_union, ← sup_assoc, sup_right_comm]

def restrictPairIndex (N M : ℕ) : Fin (N + N) → Fin ((N + M) + (N + M)) :=
  Fin.append (fun i => Fin.castAdd (N + M) (Fin.castAdd M i))
    (fun i => Fin.natAdd (N + M) (Fin.castAdd M i))

theorem restrictPairIndex_injective (N M : ℕ) : Function.Injective (restrictPairIndex N M) := by
  refine Fin.append_injective_iff.2 ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · simpa [Fin.ext_iff] using h
  · simpa [Fin.ext_iff] using h
  · rw [Fin.ext_iff] at h; simp at h; omega

theorem hasGroupLaw_append_of_eq {M : ℕ} {c : Fin M → Ω} (Φ : AutomorphismFamily κg K a) (Φ'' : AutomorphismFamily κg K (Fin.append a c))
    (h1 : ∀ f ∈ K, Φ''.g f = Φ.g f) (hP : Φ.HasGroupLaw) : Φ''.HasGroupLaw := by
  obtain ⟨c₀, hc₀, hlaw⟩ := hP
  refine ⟨Fin.append c₀ 0, fun t => ?_, fun a' a'' hG Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  · induction t using Fin.addCases with
    | left i => simpa using hc₀ i
    | right j => simp
  have hG2 : IsGaussTuple (normValuation Ω) K.val (Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M)) 1 := by
    have := isGaussTuple_comp_of_injective hG (restrictPairIndex_injective N M)
    have e : Fin.append a' a'' ∘ restrictPairIndex N M = Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M) := by
      funext t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [restrictPairIndex, Function.comp_apply, Fin.append_left]
      · simp only [restrictPairIndex, Function.comp_apply, Fin.append_right]
    rw [e] at this
    exact this
  have res : ∀ (a₁ : Fin (N + M) → Ω) (Q Q' : K →ₐ[k] Ω), Φ''.MovesTo true a₁ Q Q' →
      Φ.MovesTo true (a₁ ∘ Fin.castAdd M) Q Q' := by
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

end Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

namespace Desingularization.LogResolution.AdditiveWords
universe u
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

theorem familiesExtend (k Ω : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : FamiliesExtend k Ω := by
  intro κg hB K N a hK ha
  refine ⟨fun m b r hr hb => ⟨isGaussTuple_swap ha hb, fun Φ => exists_extension_to_adjoinTuple hB hK hr hb Φ,
    fun i hN => exists_isTorusAction_adjoinTuple hB hK hr hb ha i hN⟩, fun M c hc Φ => ?_⟩
  have h11 : (1 : Fin (N + M) → ℝ≥0) = Fin.append (fun _ => (1 : ℝ≥0)) (fun _ => 1) := by
    funext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;> simp
  rw [h11] at hc
  have hcKa : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val c (fun _ => 1) := isGaussTuple_of_append hc
  obtain ⟨Φ', h1, h2, -, -⟩ := exists_extension_to_adjoinTuple hB hK (fun _ => one_pos) hcKa Φ
  have hKh : ∀ f ∈ K, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => RelativeHenselization.mem_henselizationOver_of_mem (mem_sup_adjoin_range_of_mem K a hf)
  let Φ'' : AutomorphismFamily κg K (Fin.append a c) := ⟨Φ'.g, Φ'.iso, fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · rw [Fin.append_left]; exact Φ'.apply_param_eq i
      · rw [Fin.append_right]; exact h2 j, by rw [adjoinTuple_append]; exact Φ'.hens_eq, Φ'.linked⟩
  refine ⟨Φ'', h1, fun hP => hasGroupLaw_append_of_eq Φ Φ'' (fun f hf => h1 f (hKh f hf)) hP,
    fun hT' f hf hf0 => ?_⟩
  change ‖Φ'.g f - f‖ < ‖f‖
  rw [h1 f (hKh f hf)]; exact hT' f hf hf0

end Desingularization.LogResolution.AdditiveWords
