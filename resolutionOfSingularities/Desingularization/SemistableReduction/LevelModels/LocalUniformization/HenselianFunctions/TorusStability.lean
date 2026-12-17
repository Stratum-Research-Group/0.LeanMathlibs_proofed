import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryPermutingGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isStableUnder_refl {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : HenselizationSubalgebra.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) : IsStableUnder C a AlgEquiv.refl := by
  refine ⟨by rw [AlgEquiv.coe_refl, Set.image_id], fun i => ?_⟩
  rw [AlgEquiv.coe_refl, id]
  by_cases hx : C.x i = 0
  · rw [hx, div_zero]; exact H.mem_iff.1 (zero_mem _)
  · rw [div_self hx]; exact H.mem_iff.1 (one_mem _)

theorem exists_isStableUnder_moving_single_variable (hB : IsLargeExtension k Ω) (L : IntermediateField k Ω) {m : ℕ} (b : Fin m → Ω) {N : ℕ} (a : Fin N → Ω)
    (C : ValuationChart (normValuation Ω) (adjoinParams L b)) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams L b).val a 1)
    (H : HenselizationSubalgebra.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (htori : ∀ i, ∃ Φ : ParameterFamily (adjoinParams L b) a, Φ.IsTorusAction L b i ∧ IsStableUnder C a Φ.g)
    (g : Ω ≃ₐ[k] Ω) (hg : IsNormPreservingTorusAction (L : Set Ω) (Set.range b) a g) (i : Fin m) :
    ∃ gi : Ω ≃ₐ[k] Ω, (∀ z, ‖gi z‖ = ‖z‖) ∧ (∀ f ∈ L, gi f = f) ∧ (∀ l, gi (a l) = a l) ∧
      gi (b i) = g (b i) ∧ (∀ i', i' ≠ i → gi (b i') = b i') ∧ IsStableUnder C a gi := by
  rcases hg.2.2.2 (b i) ⟨i, rfl⟩ with h0 | ⟨l', hl'⟩
  · exact ⟨AlgEquiv.refl, fun z => rfl, fun f _ => rfl, fun l => rfl, h0.symm, fun _ _ => rfl,
      isStableUnder_refl C H⟩
  · obtain ⟨Φ, ⟨l, hL, hb⟩, hst⟩ := htori i
    obtain ⟨σ, hσ, hσK, hσa⟩ := exists_isometry_permuting_isGaussTuple hB (adjoinParams L b) C.essFiniteType hGa (Equiv.swap l l')
    have hσs : ∀ f ∈ adjoinParams L b, σ.symm f = f := fun f hf => by
      rw [AlgEquiv.symm_apply_eq]; exact (hσK f hf).symm
    have hLb : ∀ f ∈ L, f ∈ adjoinParams L b := fun f hf => (le_sup_left : L ≤ adjoinParams L b) hf
    have hbb : ∀ i', b i' ∈ adjoinParams L b := mem_adjoinParams L b
    refine ⟨σ.symm.trans (Φ.g.trans σ), norm_trans_apply_eq (norm_symm_apply_eq hσ) (norm_trans_apply_eq Φ.iso hσ), fun f hf => ?_,
      fun j => ?_, ?_, fun i' hi' => ?_,
      isStableUnder_conj C H hσ (fun f hf => hσK f (BallNormStability.mem_of_mem_valuationChart_ring C f hf)) (Equiv.swap l l') hσa hst⟩
    · simp only [AlgEquiv.trans_apply]
      rw [hσs f (hLb f hf), hL f hf, hσK f (hLb f hf)]
    · simp only [AlgEquiv.trans_apply]
      have e1 : σ.symm (a j) = a (Equiv.swap l l' j) := by
        rw [AlgEquiv.symm_apply_eq, hσa, Equiv.swap_apply_self]
      rw [e1, Φ.map_param, ← e1, AlgEquiv.apply_symm_apply]
    · simp only [AlgEquiv.trans_apply]
      rw [hσs _ (hbb i), hb i, if_pos rfl, map_mul, map_add, map_one, hσa, Equiv.swap_apply_left,
        hσK _ (hbb i), hl']
    · simp only [AlgEquiv.trans_apply]
      rw [hσs _ (hbb i'), hb i', if_neg hi', hσK _ (hbb i')]

end LiftedCoordinateAction

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LiftedCoordinateAction in
theorem stableAtOfTorusComposite (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    StableAtOfTorusComposite k Ω := by
  intro _ _ _ hB L m b N a C _ hGa htori g hg _
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  obtain ⟨H⟩ := MonomialSumsInAdjoinParams.nonempty_henselizationSubalgebra hw hGa C
  choose gi hiso hLf haf hbi hbo hst using fun i => exists_isStableUnder_moving_single_variable hB L b a C hGa H htori g hg i
  have hgfix : ∀ i i', i' ≠ i → gi i (g (b i')) = g (b i') := by
    intro i i' hne
    rcases hg.2.2.2 (b i') ⟨i', rfl⟩ with h0 | ⟨l', hl'⟩
    · rw [h0, hbo i i' hne]
    · rw [hl', map_mul, map_add, map_one, haf, hbo i i' hne]
  let comp : List (Fin m) → Ω ≃ₐ[k] Ω := fun l => l.foldr (fun i acc => acc.trans (gi i)) AlgEquiv.refl
  have key : ∀ l : List (Fin m), l.Nodup → (∀ z, ‖comp l z‖ = ‖z‖) ∧ (∀ f ∈ L, comp l f = f) ∧
      (∀ j, comp l (a j) = a j) ∧ (∀ i', comp l (b i') = if i' ∈ l then g (b i') else b i') ∧
      IsStableUnder C a (comp l) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨fun z => rfl, fun f _ => rfl, fun j => rfl, fun i' => by simp [comp],
        isStableUnder_refl C H⟩
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hnd.2
      have ec : comp (i :: l) = (comp l).trans (gi i) := rfl
      rw [ec]
      refine ⟨norm_trans_apply_eq h1 (hiso i), fun f hf => ?_, fun j => ?_, fun i' => ?_, isStableUnder_trans C H (hst i) h5⟩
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
  have hle : adjoinParams (adjoinParams L b) a ≤ BallNormStability.equalizerField (G₀ : Ω →ₐ[k] Ω) (g : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (fun f hf => ?_) ?_) ?_
    · change G₀ f = g f; rw [k2 f hf, hg.2.2.1 f hf]
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      change G₀ (b i) = g (b i); rw [k4 i, if_pos (List.mem_finRange i)]
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
      change G₀ (a i) = g (a i); rw [k3 i, hg.2.1 i]
  have hBle : ∀ f ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a), f ∈ adjoinParams (adjoinParams L b) a := by
    have : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ (adjoinParams (adjoinParams L b) a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
      refine sup_le (fun f hf => (le_sup_left : adjoinParams L b ≤ adjoinParams (adjoinParams L b) a) (BallNormStability.mem_of_mem_valuationChart_ring C f hf)) ?_
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩; exact mem_adjoinParams (adjoinParams L b) a i
    exact fun f hf => this hf
  exact isStableUnder_congr C H k1 hg.1 (fun f hf => hle (hBle f hf)) k5

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
