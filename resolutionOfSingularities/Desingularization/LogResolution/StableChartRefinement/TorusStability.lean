import Desingularization.LogResolution.StableChartRefinement.StabilityCongruence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilityUnderIsometries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isStableAt_refl {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg (C.R ⊔ Algebra.adjoin k (Set.range a))) : IsStableAt κg C a AlgEquiv.refl := by
  refine ⟨by rw [AlgEquiv.coe_refl, Set.image_id], fun i => ?_⟩
  rw [AlgEquiv.coe_refl, id]
  by_cases hx : C.x i = 0
  · rw [hx, div_zero]
    exact H.mem_henselizationSubalgebra_iff.1 (zero_mem _)
  · rw [div_self hx]
    exact H.mem_henselizationSubalgebra_iff.1 (one_mem _)

theorem exists_isStableAt_agreeing_at_coord [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (L : IntermediateField k Ω) {m : ℕ} (b : Fin m → Ω) {N : ℕ} (a : Fin N → Ω)
    (C : ValuationChart (normValuation Ω) (adjoinTuple L b)) (hS : IsSmall (adjoinTuple L b)) (hκ : ∀ c ∈ κg, c ∈ adjoinTuple L b) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple L b).val a 1)
    (H : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsBoundedAlgebraOverGround p κg (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (htori : ∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple L b) a, Φ.IsTorusAction L b i ∧ IsStableAt κg C a Φ.g)
    (g : Ω ≃ₐ[k] Ω) (hg : IsTorusAction (L : Set Ω) (Set.range b) a g) (i : Fin m) :
    ∃ gi : Ω ≃ₐ[k] Ω, (∀ z, ‖gi z‖ = ‖z‖) ∧ (∀ f ∈ L, gi f = f) ∧ (∀ l, gi (a l) = a l) ∧
      gi (b i) = g (b i) ∧ (∀ i', i' ≠ i → gi (b i') = b i') ∧ IsStableAt κg C a gi := by
  rcases hg.2.2.2 (b i) ⟨i, rfl⟩ with h0 | ⟨l', hl'⟩
  · exact ⟨AlgEquiv.refl, fun z => rfl, fun f _ => rfl, fun l => rfl, h0.symm, fun _ _ => rfl,
      isStableAt_refl C H⟩
  · obtain ⟨Φ, ⟨l, hL, hb⟩, hst⟩ := htori i
    obtain ⟨σ, hσ, hσK, hσa⟩ := exists_isometry_permuting_isGaussTuple hB (adjoinTuple L b) hS hGa (Equiv.swap l l')
    have hσs : ∀ f ∈ adjoinTuple L b, σ.symm f = f := fun f hf => by
      rw [AlgEquiv.symm_apply_eq]
      exact (hσK f hf).symm
    have hLb : ∀ f ∈ L, f ∈ adjoinTuple L b := fun f hf => (le_sup_left : L ≤ adjoinTuple L b) hf
    have hbb : ∀ i', b i' ∈ adjoinTuple L b := mem_adjoinTuple L b
    refine ⟨σ.symm.trans (Φ.g.trans σ), norm_trans_apply_of_norm_apply (norm_symm_apply_of_norm_apply hσ) (norm_trans_apply_of_norm_apply Φ.iso hσ), fun f hf => ?_,
      fun j => ?_, ?_, fun i' hi' => ?_,
      isStableAt_conj C H hσ (fun f hf => hσK f (C.mem_of_mem_centerRing hf)) (fun c hc => hσK c (hκ c hc)) (Equiv.swap l l') hσa hst⟩
    · simp only [AlgEquiv.trans_apply]
      rw [hσs f (hLb f hf), hL f hf, hσK f (hLb f hf)]
    · simp only [AlgEquiv.trans_apply]
      have e1 : σ.symm (a j) = a (Equiv.swap l l' j) := by
        rw [AlgEquiv.symm_apply_eq, hσa, Equiv.swap_apply_self]
      rw [e1, Φ.apply_param_eq, ← e1, AlgEquiv.apply_symm_apply]
    · simp only [AlgEquiv.trans_apply]
      rw [hσs _ (hbb i), hb i, if_pos rfl, map_mul, map_add, map_one, hσa, Equiv.swap_apply_left,
        hσK _ (hbb i), hl']
    · simp only [AlgEquiv.trans_apply]
      rw [hσs _ (hbb i'), hb i', if_neg hi', hσK _ (hbb i')]

end StabilityUnderIsometries

open Desingularization.LogResolution.PushedBall.StabilityUnderIsometries in
theorem torusStability (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    TorusStability k Ω := by
  intro κg _ _ _ hB L m b N a C hG hL _ hGa htori g hg _
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have H := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p hG hGa
  have hS : IsSmall (adjoinTuple L b) := max_lt (Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.BoundedCoefficients.mk_adjoinFamily_lt hL.2 b) ((le_max_right _ _).trans_lt hL.2)
  have hκ : ∀ c ∈ κg, c ∈ adjoinTuple L b := fun c hc => C.mem_of_mem_centerRing ((Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.isBoundedAlgebraOverGround_centerRing (p := p) hG).gr c hc)
  choose gi hiso hLf haf hbi hbo hst using fun i => exists_isStableAt_agreeing_at_coord hB L b a C hS hκ hGa H htori g hg i
  have hgfix : ∀ i i', i' ≠ i → gi i (g (b i')) = g (b i') := by
    intro i i' hne
    rcases hg.2.2.2 (b i') ⟨i', rfl⟩ with h0 | ⟨l', hl'⟩
    · rw [h0, hbo i i' hne]
    · rw [hl', map_mul, map_add, map_one, haf, hbo i i' hne]
  let comp : List (Fin m) → Ω ≃ₐ[k] Ω := fun l => l.foldr (fun i acc => acc.trans (gi i)) AlgEquiv.refl
  have key : ∀ l : List (Fin m), l.Nodup → (∀ z, ‖comp l z‖ = ‖z‖) ∧ (∀ f ∈ L, comp l f = f) ∧
      (∀ j, comp l (a j) = a j) ∧ (∀ i', comp l (b i') = if i' ∈ l then g (b i') else b i') ∧
      IsStableAt κg C a (comp l) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨fun z => rfl, fun f _ => rfl, fun j => rfl, fun i' => by simp [comp],
        isStableAt_refl C H⟩
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hnd.2
      have ec : comp (i :: l) = (comp l).trans (gi i) := rfl
      rw [ec]
      refine ⟨norm_trans_apply_of_norm_apply h1 (hiso i), fun f hf => ?_, fun j => ?_, fun i' => ?_, isStableAt_trans C H (hst i) h5⟩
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
  have hle : adjoinTuple (adjoinTuple L b) a ≤ (RingHom.eqLocusField (G₀ : Ω →+* Ω) (g : Ω →+* Ω)).toIntermediateField
      (fun c => (G₀.commutes c).trans (g.commutes c).symm) := by
    refine sup_le (sup_le (fun f hf => ?_) ?_) ?_
    · change G₀ f = g f
      rw [k2 f hf, hg.2.2.1 f hf]
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change G₀ (b i) = g (b i)
      rw [k4 i, if_pos (List.mem_finRange i)]
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change G₀ (a i) = g (a i)
      rw [k3 i, hg.2.1 i]
  have hBle : ∀ f ∈ C.R ⊔ Algebra.adjoin k (Set.range a), f ∈ adjoinTuple (adjoinTuple L b) a := by
    have : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple (adjoinTuple L b) a).toSubalgebra := by
      refine sup_le (fun f hf => (le_sup_left : adjoinTuple L b ≤ adjoinTuple (adjoinTuple L b) a) (C.mem_of_mem_centerRing hf)) ?_
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact mem_adjoinTuple (adjoinTuple L b) a i
    exact fun f hf => this hf
  exact isStableAt_congr C H k1 hg.1 (fun f hf => hle (hBle f hf)) k5

end Desingularization.LogResolution.PushedBall
