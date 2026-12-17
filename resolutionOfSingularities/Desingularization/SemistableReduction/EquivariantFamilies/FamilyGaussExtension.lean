import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.TorusGroupLaw
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction
universe u
variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem range_fin_append {M : ℕ} (c : Fin M → Ω) : range (Fin.append a c) = range a ∪ range c := by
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
  rw [range_fin_append, adjoin_union, ← sup_assoc, sup_right_comm]

def appendRestrictIndex (N M : ℕ) : Fin (N + N) → Fin ((N + M) + (N + M)) :=
  Fin.append (fun i => Fin.castAdd (N + M) (Fin.castAdd M i))
    (fun i => Fin.natAdd (N + M) (Fin.castAdd M i))

theorem appendRestrictIndex_injective (N M : ℕ) : Function.Injective (appendRestrictIndex N M) := by
  refine Fin.append_injective_iff.2 ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · simpa [Fin.ext_iff] using h
  · simpa [Fin.ext_iff] using h
  · rw [Fin.ext_iff] at h; simp at h; omega

theorem isGroupLaw_append {M : ℕ} {c : Fin M → Ω} (Φ : IsometricFamily K a) (Φ'' : IsometricFamily K (Fin.append a c))
    (h1 : ∀ f ∈ K, Φ''.g f = Φ.g f) (hP : Φ.IsGroupLaw) : Φ''.IsGroupLaw := by
  obtain ⟨c₀, hc₀, hlaw⟩ := hP
  refine ⟨Fin.append c₀ 0, fun t => ?_, fun a' a'' hG Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  · induction t using Fin.addCases with
    | left i => simpa using hc₀ i
    | right j => simp
  have hG2 : IsGaussTuple (normValuation Ω) K.val (Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M)) 1 := by
    have := isGaussTuple_comp_injective hG (appendRestrictIndex_injective N M)
    have e : Fin.append a' a'' ∘ appendRestrictIndex N M = Fin.append (a' ∘ Fin.castAdd M) (a'' ∘ Fin.castAdd M) := by
      funext t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [appendRestrictIndex, Function.comp_apply, Fin.append_left]
      · simp only [appendRestrictIndex, Function.comp_apply, Fin.append_right]
    rw [e] at this
    exact this
  have res : ∀ (a₁ : Fin (N + M) → Ω) (Q Q' : K →ₐ[k] Ω), Φ''.Moves true a₁ Q Q' →
      Φ.Moves true (a₁ ∘ Fin.castAdd M) Q Q' := by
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

end Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

namespace Desingularization.SemistableReduction.EquivariantActions
universe u
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

theorem familiesExtendToGaussExtensions (k Ω : Type u) [Field k] [Desingularization.PerfectBaseField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : FamiliesExtendToGaussExtensions k Ω := by
  intro hB K N a hKf ha
  have hT : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => by
    rw [normValuation_apply]; ext; simpa using hB.triv c hc
  have hH : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω (normValuation Ω) := ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hT
  have := hKf
  have hK : Algebra.trdeg k K < Cardinal.aleph0 := trdeg_lt_aleph0 k K
  refine ⟨fun m b r hr hb => ⟨isGaussTuple_sup_adjoin_symm ha hb, fun Φ => exists_isometricFamily_extend_adjoinTuple hB hH hK hr hb Φ,
    fun i hN => exists_isTorus_isGroupLaw hB hK hr hb ha i hN⟩, fun M c hc Φ => ?_⟩
  have h11 : (1 : Fin (N + M) → ℝ≥0) = Fin.append (fun _ => (1 : ℝ≥0)) (fun _ => 1) := by
    funext t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;> simp
  rw [h11] at hc
  have hcKa : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val c (fun _ => 1) := isGaussTuple_sup_adjoin_of_append hc
  obtain ⟨Φ', h1, h2, -, -⟩ := exists_isometricFamily_extend_adjoinTuple hB hH hK (fun _ => one_pos) hcKa Φ
  have hKh : ∀ f ∈ K, f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple K a) := fun f hf => (hH _).2.1 (mem_sup_adjoin_range_of_mem K a hf)
  let Φ'' : IsometricFamily K (Fin.append a c) := ⟨Φ'.g, Φ'.iso, fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · rw [Fin.append_left]; exact Φ'.apply_param i
      · rw [Fin.append_right]; exact h2 j, by rw [adjoinTuple_append]; exact Φ'.hens_eq⟩
  refine ⟨Φ'', h1, fun hP => isGroupLaw_append Φ Φ'' (fun f hf => h1 f (hKh f hf)) hP,
    fun hT' f hf hf0 => ?_⟩
  change ‖Φ'.g f - f‖ < ‖f‖
  rw [h1 f (hKh f hf)]; exact hT' f hf hf0

end Desingularization.SemistableReduction.EquivariantActions
