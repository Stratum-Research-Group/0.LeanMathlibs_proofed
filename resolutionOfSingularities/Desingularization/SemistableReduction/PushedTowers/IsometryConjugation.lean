import Desingularization.SemistableReduction.PushedTowers.PushedFieldCoordinates
import Desingularization.SemistableReduction.StableCharts.GaussTorusAction
import Desingularization.SemistableReduction.StableCharts.HenselizationAutomorphisms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace IsometryConjugation
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω}

theorem map_mem_henselization_of_isometry (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) {x : Ω} (hx : x ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L b)) :
    j x ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple L b) := by
  have hH := GaussTorusAction.henselizationIsImmediateIdempotent_normValuation (k := k) (Ω := Ω)
  refine DominatingCharts.map_mem_henselization_of_map_mem hH j hj (adjoinTuple L b) (adjoinTuple L b)
    (DominatingCharts.map_mem_henselization_of_adjoinTuple hH j L (adjoinTuple L b) b (fun f hf => ?_) (fun i => ?_)) hx
  · rw [hjL f hf]; exact GaussTorusAction.mem_henselization_of_mem ((le_sup_left : L ≤ adjoinTuple L b) hf)
  · rw [hjb i]; exact GaussTorusAction.mem_henselization_of_mem (ChartCast.mem_adjoinTuple L b (σ i))

noncomputable def conjOfIsometry (τ : IsometricFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) : IsometricFamily L b where
  g := j.symm.trans (τ.g.trans j)
  iso z := by
    change ‖j (τ.g (j.symm z))‖ = ‖z‖
    rw [hj, τ.iso, GaussTorusAction.norm_symm_apply_eq_of_norm_apply_eq hj]
  apply_param i := by
    change j (τ.g (j.symm (b i))) = b i
    have h1 : j.symm (b i) = b (σ.symm i) := by
      rw [AlgEquiv.symm_apply_eq, hjb, Equiv.apply_symm_apply]
    rw [h1, τ.apply_param, hjb, Equiv.apply_symm_apply]
  hens_eq := by
    refine GaussTorusAction.image_henselization_adjoinTuple_eq (g := j.symm.trans (τ.g.trans j)) ?_ ?_ ?_
    · intro z
      change ‖j (τ.g (j.symm z))‖ = ‖z‖
      rw [hj, τ.iso, GaussTorusAction.norm_symm_apply_eq_of_norm_apply_eq hj]
    · intro i
      change j (τ.g (j.symm (b i))) = b i
      have h1 : j.symm (b i) = b (σ.symm i) := by
        rw [AlgEquiv.symm_apply_eq, hjb, Equiv.apply_symm_apply]
      rw [h1, τ.apply_param, hjb, Equiv.apply_symm_apply]
    · intro f hf
      have hs : j.symm f = f := GaussTorusAction.symm_apply_eq_self_of_apply_eq_self (hjL f hf)
      constructor
      · change j (τ.g (j.symm f)) ∈ _
        rw [hs]; exact map_mem_henselization_of_isometry j hj σ hjL hjb (HenselizationAlgEquiv.toAlgEquiv_mem_henselization τ hf)
      · change j (τ.g.symm (j.symm f)) ∈ _
        rw [hs]; exact map_mem_henselization_of_isometry j hj σ hjL hjb (HenselizationAlgEquiv.toAlgEquiv_symm_mem_henselization τ hf)

theorem conjOfIsometry_toAlgEquiv_apply (τ : IsometricFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (z : Ω) :
    (conjOfIsometry τ j hj σ hjL hjb).g z = j (τ.g (j.symm z)) := rfl

theorem moves_comp_perm_of_conjOfIsometry_moves (τ : IsometricFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (a' : Fin M → Ω) (Q Q' : L →ₐ[k] Ω)
    (h : (conjOfIsometry τ j hj σ hjL hjb).Moves true a' Q Q') : τ.Moves true (a' ∘ σ) Q Q' := by
  obtain ⟨j₁, hj₁, hQ, ha, hQ'⟩ := h
  refine ⟨j.trans j₁, fun z => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · change ‖j₁ (j z)‖ = ‖z‖; rw [hj₁, hj]
  · change j₁ (j f) = Q f; rw [hjL f f.2]; exact hQ f
  · change j₁ (j (b i)) = a' (σ i); rw [hjb, ha]
  · have := hQ' f
    simp only [if_true] at this ⊢
    rw [this, conjOfIsometry_toAlgEquiv_apply]
    change j₁ (j (τ.g (j.symm f))) = j₁ (j (τ.g f))
    rw [GaussTorusAction.symm_apply_eq_self_of_apply_eq_self (hjL f f.2)]

theorem injective_finSumFinEquiv_sumMap_perm (σ : Equiv.Perm (Fin M)) :
    Function.Injective (fun i : Fin (M + M) => finSumFinEquiv (Sum.map σ σ (finSumFinEquiv.symm i))) := by
  intro x y hxy
  have := finSumFinEquiv.injective hxy
  have h2 : Sum.map σ σ (finSumFinEquiv.symm x) = Sum.map σ σ (finSumFinEquiv.symm y) := this
  exact finSumFinEquiv.symm.injective (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩ h2)

theorem isGaussTuple_append_comp_perm {a' a'' : Fin M → Ω} (σ : Equiv.Perm (Fin M))
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') 1) : IsGaussTuple (normValuation Ω) L.val (Fin.append (a' ∘ σ) (a'' ∘ σ)) 1 := by
  have h := EquivariantActions.GaussTupleAppend.isGaussTuple_comp_injective hG (injective_finSumFinEquiv_sumMap_perm σ)
  have he : (Fin.append a' a'' ∘ fun i : Fin (M + M) => finSumFinEquiv (Sum.map σ σ (finSumFinEquiv.symm i))) =
      Fin.append (a' ∘ σ) (a'' ∘ σ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_apply_left,
        Fin.append_left]
    · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right,
        Fin.append_right]
  rw [he] at h
  exact h

theorem conjOfIsometry_isGroupLaw (τ : IsometricFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (hτ : τ.IsGroupLaw) :
    (conjOfIsometry τ j hj σ hjL hjb).IsGroupLaw := by
  obtain ⟨c, hc, hg⟩ := hτ
  refine ⟨c ∘ σ.symm, fun i => hc _, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  have h3' := moves_comp_perm_of_conjOfIsometry_moves τ j hj σ hjL hjb _ _ _ h3
  refine hg (a' ∘ σ) (a'' ∘ σ) (isGaussTuple_append_comp_perm σ hG) Q₁ Q₂ Q₃ (moves_comp_perm_of_conjOfIsometry_moves τ j hj σ hjL hjb _ _ _ h1)
    (moves_comp_perm_of_conjOfIsometry_moves τ j hj σ hjL hjb _ _ _ h2) ?_
  convert h3' using 2
  simp

theorem exists_isometry_fixing_permuting (hB : LargeField k Ω) (hfin : Algebra.trdeg k (adjoinTuple L b) < Cardinal.aleph0)
    (hG : IsGaussTuple (normValuation Ω) L.val b 1) (σ : Equiv.Perm (Fin M)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f ∈ L, j f = f) ∧ ∀ i, j (b i) = b (σ i) := by
  have h := EquivariantActions.GaussTupleAppend.isGaussTuple_comp_injective hG σ.injective
  have h1 : ((1 : Fin M → ℝ≥0) ∘ σ) = 1 := rfl
  rw [h1] at h
  obtain ⟨j, hj, hjL, hjb⟩ := DominatingCharts.exists_isometric_algEquiv_extending hB hfin hG L.val (fun _ => rfl) h
  exact ⟨j, hj, fun f hf => hjL ⟨f, hf⟩, hjb⟩

end IsometryConjugation

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum.IsometryConjugation in
theorem existsTorusOfPushedParameter : ExistsTorusOfPushedParameter k Ω := by
  intro _ _ _ hB K N a n FF hK hN p nA ℓA X Y
  classical
  obtain ⟨hfixK, l, hl⟩ := Y.τ_eq
  have hsub : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange, f ∈ Y.Q.fieldRange := by
    intro f hf
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hfix : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange, Y.τ.g f = f := by
    intro f hf
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact hfixK _ x.2
  have huL : Y.u ∈ Y.Q.fieldRange :=
    AlgHom.mem_fieldRange.2 ⟨⟨Y.u, ChartCast.mem_adjoinTuple K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  revert hl
  refine Fin.addCases (fun l0 hl0 => ?_) (fun m hm => ?_) l
  · exact ⟨Y.τ, l0, Y.grp.2.2, hfix, by rw [hl0, Fin.append_left]⟩
  · set σ : Equiv.Perm (Fin (N + X.e)) := Equiv.swap (Fin.castAdd X.e ⟨0, hN⟩) (Fin.natAdd N m) with hσ
    obtain ⟨j, hj, hjL, hjb⟩ := exists_isometry_fixing_permuting hB
      (ChartCast.trdeg_adjoinTuple_lt_alephZero (ChartCast.trdeg_lt_alephZero_of_isFullValuation Y.full) (Fin.append a Y.c)) Y.gauss₁ σ
    refine ⟨conjOfIsometry Y.τ j hj σ hjL hjb, ⟨0, hN⟩, conjOfIsometry_isGroupLaw _ _ _ _ _ _ Y.grp.2.2, fun f hf => ?_, ?_⟩
    · rw [conjOfIsometry_toAlgEquiv_apply, GaussTorusAction.symm_apply_eq_self_of_apply_eq_self (hjL f (hsub f hf)), hfix f hf, hjL f (hsub f hf)]
    · rw [conjOfIsometry_toAlgEquiv_apply, GaussTorusAction.symm_apply_eq_self_of_apply_eq_self (hjL _ huL), hm, map_mul, map_add, map_one, hjL _ huL, hjb, hσ,
        Equiv.swap_apply_right, Fin.append_left]

end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
