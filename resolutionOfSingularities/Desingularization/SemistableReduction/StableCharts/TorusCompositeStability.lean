import Desingularization.SemistableReduction.StableCharts.GaussTuplePermutingIsometries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem stableAt_refl {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : LocalHenselizationToricRefinement.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a))) : StableAt C a AlgEquiv.refl := by
  refine ⟨by rw [AlgEquiv.coe_refl, Set.image_id], fun i => ?_⟩
  rw [AlgEquiv.coe_refl, id]
  by_cases hx : C.x i = 0
  · rw [hx, div_zero]; exact H.mem_subalgebra_iff.1 (zero_mem _)
  · rw [div_self hx]; exact H.mem_subalgebra_iff.1 (one_mem _)

theorem exists_isometry_moving_one_variable_stableAt (hB : LargeField k Ω) (L : IntermediateField k Ω) {m : ℕ} (b : Fin m → Ω) {N : ℕ} (a : Fin N → Ω)
    (C : MonomialChart (normValuation Ω) (adjoinTuple L b)) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1)
    (H : LocalHenselizationToricRefinement.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (htori : ∀ i, ∃ Φ : IsometricFamily (adjoinTuple L b) a, Φ.IsTorus L b i ∧ StableAt C a Φ.g)
    (g : Ω ≃ₐ[k] Ω) (hg : IsTorusAction (L : Set Ω) (Set.range b) a g) (i : Fin m) :
    ∃ gi : Ω ≃ₐ[k] Ω, (∀ z, ‖gi z‖ = ‖z‖) ∧ (∀ f ∈ L, gi f = f) ∧ (∀ l, gi (a l) = a l) ∧
      gi (b i) = g (b i) ∧ (∀ i', i' ≠ i → gi (b i') = b i') ∧ StableAt C a gi := by
  rcases hg.2.2.2 (b i) ⟨i, rfl⟩ with h0 | ⟨l', hl'⟩
  · exact ⟨AlgEquiv.refl, fun z => rfl, fun f _ => rfl, fun l => rfl, h0.symm, fun _ _ => rfl,
      stableAt_refl C H⟩
  · obtain ⟨Φ, ⟨l, hL, hb⟩, hst⟩ := htori i
    obtain ⟨σ, hσ, hσK, hσa⟩ := exists_isometry_permuting_isGaussTuple hB (adjoinTuple L b) C.essFiniteType hGa (Equiv.swap l l')
    have hσs : ∀ f ∈ adjoinTuple L b, σ.symm f = f := fun f hf => by
      rw [AlgEquiv.symm_apply_eq]; exact (hσK f hf).symm
    have hLb : ∀ f ∈ L, f ∈ adjoinTuple L b := fun f hf => (le_sup_left : L ≤ adjoinTuple L b) hf
    have hbb : ∀ i', b i' ∈ adjoinTuple L b := mem_adjoinTuple L b
    refine ⟨σ.symm.trans (Φ.g.trans σ), norm_trans_apply_eq (norm_symm_apply_eq hσ) (norm_trans_apply_eq Φ.iso hσ), fun f hf => ?_,
      fun j => ?_, ?_, fun i' hi' => ?_,
      stableAt_conj C H hσ (fun f hf => hσK f (StableToricRefinement.mem_of_mem_localRing C f hf)) (Equiv.swap l l') hσa hst⟩
    · simp only [AlgEquiv.trans_apply]
      rw [hσs f (hLb f hf), hL f hf, hσK f (hLb f hf)]
    · simp only [AlgEquiv.trans_apply]
      have e1 : σ.symm (a j) = a (Equiv.swap l l' j) := by
        rw [AlgEquiv.symm_apply_eq, hσa, Equiv.swap_apply_self]
      rw [e1, Φ.apply_param, ← e1, AlgEquiv.apply_symm_apply]
    · simp only [AlgEquiv.trans_apply]
      rw [hσs _ (hbb i), hb i, if_pos rfl, map_mul, map_add, map_one, hσa, Equiv.swap_apply_left,
        hσK _ (hbb i), hl']
    · simp only [AlgEquiv.trans_apply]
      rw [hσs _ (hbb i'), hb i', if_neg hi', hσK _ (hbb i')]

end HenselianPresentation

open Desingularization.SemistableReduction.FormalFlows.HenselianPresentation in
theorem stableAtOfTorusComposite (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    StableAtOfTorusComposite k Ω := by
  intro _ _ _ hB L m b N a C _ hGa htori g hg _
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    change ‖algebraMap k Ω c‖₊ = 1; exact Subtype.ext (hB.triv c hc)
  obtain ⟨H⟩ := AdjoinTupleMonomialSum.nonempty_henselizationSubalgebra_of_isGaussTuple hw hGa C
  choose gi hiso hLf haf hbi hbo hst using fun i => exists_isometry_moving_one_variable_stableAt hB L b a C hGa H htori g hg i
  have hgfix : ∀ i i', i' ≠ i → gi i (g (b i')) = g (b i') := by
    intro i i' hne
    rcases hg.2.2.2 (b i') ⟨i', rfl⟩ with h0 | ⟨l', hl'⟩
    · rw [h0, hbo i i' hne]
    · rw [hl', map_mul, map_add, map_one, haf, hbo i i' hne]
  let comp : List (Fin m) → Ω ≃ₐ[k] Ω := fun l => l.foldr (fun i acc => acc.trans (gi i)) AlgEquiv.refl
  have key : ∀ l : List (Fin m), l.Nodup → (∀ z, ‖comp l z‖ = ‖z‖) ∧ (∀ f ∈ L, comp l f = f) ∧
      (∀ j, comp l (a j) = a j) ∧ (∀ i', comp l (b i') = if i' ∈ l then g (b i') else b i') ∧
      StableAt C a (comp l) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨fun z => rfl, fun f _ => rfl, fun j => rfl, fun i' => by simp [comp],
        stableAt_refl C H⟩
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hnd.2
      have ec : comp (i :: l) = (comp l).trans (gi i) := rfl
      rw [ec]
      refine ⟨norm_trans_apply_eq h1 (hiso i), fun f hf => ?_, fun j => ?_, fun i' => ?_, stableAt_trans C H (hst i) h5⟩
      · rw [AlgEquiv.trans_apply, h2 f hf, hLf i f hf]
      · rw [AlgEquiv.trans_apply, h3 j, haf i j]
      · rw [AlgEquiv.trans_apply, h4 i']
        by_cases hi : i' = i
        · subst hi
          rw [if_neg hnd.1, hbi, if_pos (List.mem_cons_self)]
        · have hm : i' ∈ i :: l ↔ i' ∈ l := by simp [hi]
          by_cases hl : i' ∈ l
          · rw [if_pos hl, if_pos (hm.2 hl), hgfix i i' hi]
          · rw [if_neg hl, if_neg (fun h => hl (hm.1 h)), hbo i i' hi]
  obtain ⟨k1, k2, k3, k4, k5⟩ := key (List.finRange m) (List.nodup_finRange m)
  set G₀ := comp (List.finRange m)
  have hle : adjoinTuple (adjoinTuple L b) a ≤ StableToricRefinement.equalizerField (G₀ : Ω →ₐ[k] Ω) (g : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (fun f hf => ?_) ?_) ?_
    · change G₀ f = g f; rw [k2 f hf, hg.2.2.1 f hf]
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      change G₀ (b i) = g (b i); rw [k4 i, if_pos (List.mem_finRange i)]
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      change G₀ (a i) = g (a i); rw [k3 i, hg.2.1 i]
  have hBle : ∀ f ∈ C.R ⊔ Algebra.adjoin k (Set.range a), f ∈ adjoinTuple (adjoinTuple L b) a := by
    have : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple (adjoinTuple L b) a).toSubalgebra := by
      refine sup_le (fun f hf => (le_sup_left : adjoinTuple L b ≤ adjoinTuple (adjoinTuple L b) a) (StableToricRefinement.mem_of_mem_localRing C f hf)) ?_
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple (adjoinTuple L b) a i
    exact fun f hf => this hf
  exact stableAt_congr C H k1 hg.1 (fun f hf => hle (hBle f hf)) k5

end Desingularization.SemistableReduction.FormalFlows
