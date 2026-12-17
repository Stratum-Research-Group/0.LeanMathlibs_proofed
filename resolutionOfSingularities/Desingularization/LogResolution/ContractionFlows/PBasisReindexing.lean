import Desingularization.LogResolution.IsometricExtensions.FiberSystem
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem isPBasis_comp_equiv {K : Type u} [Field K] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {τ : ι → K} (h : IsPBasis τ) (e : ι' ≃ ι) : IsPBasis (τ ∘ e) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  let E : (ι' → Fin (ringExpChar K)) ≃ (ι → Fin (ringExpChar K)) := e.arrowCongr (Equiv.refl _)
  have hE : ∀ (I' : ι' → Fin (ringExpChar K)) (i' : ι'), E I' (e i') = I' i' := by
    intro I' i'; simp [E, Equiv.arrowCongr_apply]
  have hmon : ∀ I' : ι' → Fin (ringExpChar K),
      (∏ i', (τ ∘ e) i' ^ ((I' i' : Fin (ringExpChar K)) : ℕ)) = ∏ i, τ i ^ ((E I' i : Fin _) : ℕ) := by
    intro I'
    exact Fintype.prod_equiv e _ _ (fun i' => by simp only [Function.comp_apply, hE])
  refine ⟨fun I' => a (E I'), ?_, ?_⟩
  · rw [ha]
    exact (Fintype.sum_equiv E _ _ (fun I' => by simp only [hmon])).symm
  · intro b hb
    have hab : (fun I => b (E.symm I)) = a := by
      refine hu _ ?_
      beta_reduce
      rw [hb]
      exact Fintype.sum_equiv E _ _ (fun I' => by
        simp only [hmon, Equiv.symm_apply_apply])
    funext I'
    rw [← hab]
    simp only [Equiv.symm_apply_apply]

theorem isPBasis_of_ringExpChar_eq_one {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → K)
    (h1 : ringExpChar K = 1) : IsPBasis τ := by
  intro f
  have hI : ∀ I J : ι → Fin (ringExpChar K), I = J := by
    intro I J; funext i; apply Fin.ext; have := (I i).2; have := (J i).2; omega
  have hpos : 0 < ringExpChar K := by omega
  let I0 : ι → Fin (ringExpChar K) := fun _ => ⟨0, hpos⟩
  have hsum : ∀ a : (ι → Fin (ringExpChar K)) → K,
      (∑ I, (∏ i, τ i ^ ((I i : Fin _) : ℕ)) * a I ^ ringExpChar K) = a I0 := by
    intro a
    rw [Fintype.sum_eq_single I0 (fun I hI' => absurd (hI I I0) hI')]
    simp [I0, h1]
  refine ⟨fun _ => f, by beta_reduce; rw [hsum], fun b hb => ?_⟩
  beta_reduce at hb
  funext I
  rw [hI I I0, hb, hsum]

theorem ringExpChar_eq_of_algebra (k M : Type u) [Field k] [Field M] [Algebra k M] :
    ringExpChar k = ringExpChar M := by
  unfold ringExpChar
  rw [Algebra.ringChar_eq k M]

theorem isPBasis_of_isRelativePBasis_bot {k M : Type u} [Field k] [Field M] [Algebra k M] [PerfectField k]
    {σ : Type} [Fintype σ] [DecidableEq σ] {y : σ → M}
    (h : Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k M) y) : IsPBasis y := by
  obtain ⟨l, tb, hB, hP⟩ := h
  by_cases hq1 : ringExpChar M = 1
  · exact isPBasis_of_ringExpChar_eq_one y hq1
  have hqk := ringExpChar_eq_of_algebra k M
  have hpow : ∀ m, ∃ c : M, tb m = c ^ ringExpChar M := by
    intro m
    have hm : tb m ∈ (⊥ : IntermediateField k M) := by
      rw [hB]; exact IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
    haveI : PerfectRing k (ringExpChar k) := PerfectField.toPerfectRing (ringExpChar k)
    obtain ⟨d, hd⟩ := surjective_frobenius k (ringExpChar k) c
    refine ⟨algebraMap k M d, ?_⟩
    rw [← hc, ← hd, frobenius_def, map_pow, hqk]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have h2 := isPBasis_comp_equiv hP (Equiv.emptySum (Fin 0) σ).symm
    have he : (Sum.elim tb y ∘ (Equiv.emptySum (Fin 0) σ).symm) = y := by
      funext s; rfl
    rwa [he] at h2
  · exfalso
    set q := ringExpChar M with hq
    have hqpos : 0 < q := by
      rw [hq]; unfold ringExpChar; exact lt_max_of_lt_right Nat.one_pos
    have hq2 : 1 < q := by omega
    have hq0 : ringExpChar M ≠ 0 := by omega
    let m0 : Fin l := ⟨0, hl⟩
    obtain ⟨c, hc⟩ := hpow m0
    let Iz : (Fin l ⊕ σ) → Fin q := fun _ => ⟨0, hqpos⟩
    let I0 : (Fin l ⊕ σ) → Fin q := Function.update Iz (Sum.inl m0) ⟨1, hq2⟩
    have hne : I0 ≠ Iz := by
      intro h; have := congrFun h (Sum.inl m0); simp [I0, Iz, Fin.ext_iff] at this
    obtain ⟨a, -, hu⟩ := hP (tb m0)
    have h1 : (fun I => if I = I0 then (1 : M) else 0) = a := by
      refine hu _ ?_
      beta_reduce
      rw [Fintype.sum_eq_single I0 (fun I hI => by simp [hI, hq0])]
      simp only [if_true, one_pow, mul_one]
      rw [Fintype.prod_eq_single (Sum.inl m0) (fun i hi => by simp [I0, Iz, Function.update_of_ne hi])]
      simp [I0]
    have h2 : (fun I => if I = Iz then c else 0) = a := by
      refine hu _ ?_
      beta_reduce
      rw [Fintype.sum_eq_single Iz (fun I hI => by simp [hI, hq0])]
      simp [Iz, hc, hq]
    have := congrFun (h1.trans h2.symm) I0
    simp [hne] at this

theorem cardLtResidueField_range_comp {k L L' P : Type u} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (η : L →ₐ[k] P) (f : L' →ₐ[k] L) (h : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp f)) := by
  refine ⟨lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) h.1, h.2⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

end Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange
