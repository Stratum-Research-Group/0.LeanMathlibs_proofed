import Desingularization.SemistableReduction.EquivariantFamilies.ShiftHenselianPointAction
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ch : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem isGaussTuple_of_le {L M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (h : L ≤ M) {b : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) M.val b ρ) : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L.val b ρ := by
  refine ⟨hG.1, fun p d => ?_⟩
  have hp := hG.2 (p.map (IntermediateField.inclusion h)) d
  rw [coeff_map, eval₂_map] at hp
  exact hp

section
variable (K u a)

theorem le_adjoinTuple : K ≤ adjoinTuple K a := le_sup_left

theorem mem_adjoinTuple (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem adjoinTuple_le_adjoinTuple_sup : adjoinTuple K a ≤ adjoinTuple (K ⊔ k⟮u⟯) a := sup_le_sup_right (le_sup_adjoin u) _

theorem sup_adjoin_le_adjoinTuple : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ≤ adjoinTuple (K ⊔ k⟮u⟯) a := le_sup_left

theorem u_mem_adjoinTuple_sup (i : Fin 1) : (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) i ∈ adjoinTuple (K ⊔ k⟮u⟯) a :=
  sup_adjoin_le_adjoinTuple K u a (singleton_tuple_mem_sup_adjoin u i)

theorem mem_adjoinTuple_sup (i : Fin N) : a i ∈ adjoinTuple (K ⊔ k⟮u⟯) a := adjoinTuple_le_adjoinTuple_sup K u a (mem_adjoinTuple K a i)

theorem adjoinTuple_sup_le_sup_adjoin : adjoinTuple (K ⊔ k⟮u⟯) a ≤ adjoinTuple K a ⊔ adjoin k (range (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (le_sup_right.trans le_sup_left)
  refine adjoin_le_iff.2 fun x hx => ?_
  rw [mem_singleton_iff.1 hx]
  exact (le_sup_right : adjoin k (range (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)) ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)

end

theorem sameGraded_comp_inclusion {M M' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (h : M ≤ M')
    {P Q : M' →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hPQ : Desingularization.AbsorbingWords.SameGraded P Q) :
    Desingularization.AbsorbingWords.SameGraded (P.comp (IntermediateField.inclusion h)) (Q.comp (IntermediateField.inclusion h)) :=
  fun f hf => hPQ _ (fun h0 => hf (Subtype.ext (by simpa using congrArg Subtype.val h0)))

variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem exists_extension_shiftAction_fixing_tuple (H : ShiftHypotheses Ch j r u) (ha : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    (hu : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a).val ![u] (fun _ => r)) {s : Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ‖s‖ ≤ 1) :
    ∃ ψ : adjoinTuple (K ⊔ k⟮u⟯) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ x, ψ (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a) x) =
        shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val s x) ∧
      (∀ i, ψ ⟨a i, mem_adjoinTuple_sup K u a i⟩ = a i) ∧ (∀ x, ‖ψ x‖ = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) ∧
      Desingularization.AbsorbingWords.SameGraded (adjoinTuple (K ⊔ k⟮u⟯) a).val ψ := by
  set A := shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val s
  have hA := isShiftFixingGenerator_shiftAction_and_sameGraded (C := Ch) (j := j) (r := r) H isPointOverValuation_val hs
  let Q := A.comp (IntermediateField.inclusion (le_sup_adjoin u))
  have hKv : ((K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val).comp
      (IntermediateField.inclusion (le_sup_adjoin u)) = K.val := AlgHom.ext fun _ => rfl
  have hsgQ : Desingularization.AbsorbingWords.SameGraded K.val Q := by
    have h0 := sameGraded_comp_inclusion (le_sup_adjoin u) hA.2
    rwa [hKv] at h0
  have hQ : ∀ x, ‖Q x‖ = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := fun x => by rw [hsgQ.norm_eq]; rfl
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_isometric_extension_of_isGaussTuple (le_adjoinTuple K a) (mem_adjoinTuple K a) le_rfl (fun _ => by simp) ha hQ
    (isGaussTuple_of_sameGraded hsgQ ha)
  have hτc : τ.comp (IntermediateField.inclusion (le_adjoinTuple K a)) = Q := AlgHom.ext hτ1
  have hsgτ : Desingularization.AbsorbingWords.SameGraded (adjoinTuple K a).val τ := by
    refine sameGraded_of_isGaussTuple_of_eq_on_tuple (le_adjoinTuple K a) (mem_adjoinTuple K a) le_rfl ha (fun _ => rfl) ?_ fun i => (hτ2 i).symm
    rw [hτc]; exact hsgQ
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_isometric_extension_of_isGaussTuple (adjoinTuple_le_adjoinTuple_sup K u a) (u_mem_adjoinTuple_sup K u a) (adjoinTuple_sup_le_sup_adjoin K u a) (fun _ => H.r0) hu
    hτ3 (isGaussTuple_of_sameGraded hsgτ hu)
  have hσc : σ.comp (IntermediateField.inclusion (adjoinTuple_le_adjoinTuple_sup K u a)) = τ := AlgHom.ext hσ1
  have hsgσ : Desingularization.AbsorbingWords.SameGraded (adjoinTuple (K ⊔ k⟮u⟯) a).val σ := by
    refine sameGraded_of_isGaussTuple_of_eq_on_tuple (adjoinTuple_le_adjoinTuple_sup K u a) (u_mem_adjoinTuple_sup K u a) (adjoinTuple_sup_le_sup_adjoin K u a) hu (fun _ => rfl) ?_
      fun i => (hσ2 i).symm
    rw [hσc]; exact hsgτ
  have hσK : ∀ x : K, σ (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a)
      (IntermediateField.inclusion (le_sup_adjoin u) x)) = Q x := fun x => by
    rw [← hτ1, ← hσ1]; rfl
  refine ⟨σ, fun x => ?_, fun i => ?_, hσ3, hsgσ⟩
  · have hspec : IsShiftFixingGenerator Ch j (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)).val
        (σ.comp (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a))) s := by
      have e1 : (σ.comp (IntermediateField.inclusion (sup_adjoin_le_adjoinTuple K u a))).comp
          (IntermediateField.inclusion (le_sup_adjoin u)) = Q := AlgHom.ext hσK
      refine ⟨?_, ?_⟩
      · rw [e1]; exact hA.1.1
      · exact (hσ2 0)
    have he := eq_shiftAction_of_isShiftFixingGenerator H isPointOverValuation_val hs hspec
    exact congrArg (fun φ : (K ⊔ k⟮u⟯ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ => φ x) he
  · have he : σ ⟨a i, mem_adjoinTuple_sup K u a i⟩ = τ ⟨a i, mem_adjoinTuple K a i⟩ := hσ1 ⟨a i, mem_adjoinTuple K a i⟩
    rw [he, hτ2]

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
