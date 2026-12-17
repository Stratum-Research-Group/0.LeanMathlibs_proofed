import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TransportedSeriesDatum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTorusHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AutomorphismHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace IsometricConjugation
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω}

theorem map_mem_henselization_adjoinParams (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) {x : Ω} (hx : x ∈ henselization (normValuation Ω) (adjoinParams L b)) :
    j x ∈ henselization (normValuation Ω) (adjoinParams L b) := by
  have hH := GaussTorus.henselizationIsImmediateField_normValuation (k := k) (Ω := Ω)
  refine EventuallyOnCharts.map_mem_henselization_of_mem_henselization hH j hj (adjoinParams L b) (adjoinParams L b)
    (EventuallyOnCharts.adjoinParams_map_mem_henselization hH j L (adjoinParams L b) b (fun f hf => ?_) (fun i => ?_)) hx
  · rw [hjL f hf]
    exact GaussTorus.mem_henselization_of_mem ((le_sup_left : L ≤ adjoinParams L b) hf)
  · rw [hjb i]
    exact GaussTorus.mem_henselization_of_mem (CastChart.apply_mem_adjoinParams L b (σ i))

noncomputable def conjByIsometricEquiv (τ : ParameterFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) : ParameterFamily L b where
  g := j.symm.trans (τ.g.trans j)
  iso z := by
    change ‖j (τ.g (j.symm z))‖ = ‖z‖
    rw [hj, τ.iso, GaussTorus.norm_symm_apply_of_isometry hj]
  map_param i := by
    change j (τ.g (j.symm (b i))) = b i
    have h1 : j.symm (b i) = b (σ.symm i) := by
      rw [AlgEquiv.symm_apply_eq, hjb, Equiv.apply_symm_apply]
    rw [h1, τ.map_param, hjb, Equiv.apply_symm_apply]
  hens_eq := by
    refine GaussTorus.image_henselization_adjoinParams_eq (g := j.symm.trans (τ.g.trans j)) ?_ ?_ ?_
    · intro z
      change ‖j (τ.g (j.symm z))‖ = ‖z‖
      rw [hj, τ.iso, GaussTorus.norm_symm_apply_of_isometry hj]
    · intro i
      change j (τ.g (j.symm (b i))) = b i
      have h1 : j.symm (b i) = b (σ.symm i) := by
        rw [AlgEquiv.symm_apply_eq, hjb, Equiv.apply_symm_apply]
      rw [h1, τ.map_param, hjb, Equiv.apply_symm_apply]
    · intro f hf
      have hs : j.symm f = f := GaussTorus.symm_apply_eq_self_of_apply_eq_self (hjL f hf)
      constructor
      · change j (τ.g (j.symm f)) ∈ _
        rw [hs]; exact map_mem_henselization_adjoinParams j hj σ hjL hjb (HenselizationAutomorphisms.aut_mem_henselization τ hf)
      · change j (τ.g.symm (j.symm f)) ∈ _
        rw [hs]; exact map_mem_henselization_adjoinParams j hj σ hjL hjb (HenselizationAutomorphisms.aut_symm_mem_henselization τ hf)

theorem conjByIsometricEquiv_aut (τ : ParameterFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (z : Ω) :
    (conjByIsometricEquiv τ j hj σ hjL hjb).g z = j (τ.g (j.symm z)) := rfl

theorem isTranslate_of_conjByIsometricEquiv_isTranslate (τ : ParameterFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (a' : Fin M → Ω) (Q Q' : L →ₐ[k] Ω)
    (h : (conjByIsometricEquiv τ j hj σ hjL hjb).IsTranslate true a' Q Q') : τ.IsTranslate true (a' ∘ σ) Q Q' := by
  obtain ⟨j₁, hj₁, hQ, ha, hQ'⟩ := h
  refine ⟨j.trans j₁, fun z => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · change ‖j₁ (j z)‖ = ‖z‖
    rw [hj₁, hj]
  · change j₁ (j f) = Q f
    rw [hjL f f.2]
    exact hQ f
  · change j₁ (j (b i)) = a' (σ i)
    rw [hjb, ha]
  · have := hQ' f
    simp only [if_true] at this ⊢
    rw [this, conjByIsometricEquiv_aut]
    change j₁ (j (τ.g (j.symm f))) = j₁ (j (τ.g f))
    rw [GaussTorus.symm_apply_eq_self_of_apply_eq_self (hjL f f.2)]

theorem injective_finSumFinEquiv_sum_map_perm (σ : Equiv.Perm (Fin M)) :
    Function.Injective (fun i : Fin (M + M) => finSumFinEquiv (Sum.map σ σ (finSumFinEquiv.symm i))) := by
  intro x y hxy
  have h1 := finSumFinEquiv.injective hxy
  have h2 : Sum.map σ σ (finSumFinEquiv.symm x) = Sum.map σ σ (finSumFinEquiv.symm y) := h1
  exact finSumFinEquiv.symm.injective (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩ h2)

theorem isGaussTuple_append_comp_perm {a' a'' : Fin M → Ω} (σ : Equiv.Perm (Fin M))
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') 1) : IsGaussTuple (normValuation Ω) L.val (Fin.append (a' ∘ σ) (a'' ∘ σ)) 1 := by
  have h := AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective hG (injective_finSumFinEquiv_sum_map_perm σ)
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

theorem hasGroupLaw_conjByIsometricEquiv (τ : ParameterFamily L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M))
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (hτ : τ.HasGroupLaw) :
    (conjByIsometricEquiv τ j hj σ hjL hjb).HasGroupLaw := by
  obtain ⟨c, hc, hg⟩ := hτ
  refine ⟨c ∘ σ.symm, fun i => hc _, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  have h3' := isTranslate_of_conjByIsometricEquiv_isTranslate τ j hj σ hjL hjb _ _ _ h3
  refine hg (a' ∘ σ) (a'' ∘ σ) (isGaussTuple_append_comp_perm σ hG) Q₁ Q₂ Q₃ (isTranslate_of_conjByIsometricEquiv_isTranslate τ j hj σ hjL hjb _ _ _ h1)
    (isTranslate_of_conjByIsometricEquiv_isTranslate τ j hj σ hjL hjb _ _ _ h2) ?_
  convert h3' using 2
  simp

theorem exists_isometric_algEquiv_permuting_params (hB : IsLargeExtension k Ω) (hfin : Algebra.trdeg k (adjoinParams L b) < Cardinal.aleph0)
    (hG : IsGaussTuple (normValuation Ω) L.val b 1) (σ : Equiv.Perm (Fin M)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f ∈ L, j f = f) ∧ ∀ i, j (b i) = b (σ i) := by
  have h := AbsorbingWords.AppendedGaussTuple.isGaussTuple_comp_of_injective hG σ.injective
  have h1 : ((1 : Fin M → ℝ≥0) ∘ σ) = 1 := rfl
  rw [h1] at h
  obtain ⟨j, hj, hjL, hjb⟩ := EventuallyOnCharts.exists_isometric_algEquiv_of_isGaussTuple hB hfin hG L.val (fun _ => rfl) h
  exact ⟨j, hj, fun f hf => hjL ⟨f, hf⟩, hjb⟩

end IsometricConjugation

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IsometricConjugation in
theorem uniformizerTorusExists : UniformizerTorusExists k Ω := by
  intro _ _ _ hB K N a n FF hK hN p nA ℓA X Y
  classical
  obtain ⟨hfixK, l, hl⟩ := Y.τ_eq
  have hsub : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))).fieldRange,
      f ∈ Y.Q.fieldRange := by
    intro f hf
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hfix : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))).fieldRange,
      Y.τ.g f = f := by
    intro f hf
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact hfixK _ x.2
  have huL : Y.u ∈ Y.Q.fieldRange :=
    AlgHom.mem_fieldRange.2 ⟨⟨Y.u, CastChart.apply_mem_adjoinParams K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  revert hl
  refine Fin.addCases (fun l0 hl0 => ?_) (fun m hm => ?_) l
  · exact ⟨Y.τ, l0, Y.grp.2.2, hfix, by rw [hl0, Fin.append_left]⟩
  · set σ : Equiv.Perm (Fin (N + X.e)) := Equiv.swap (Fin.castAdd X.e ⟨0, hN⟩) (Fin.natAdd N m) with hσ
    obtain ⟨j, hj, hjL, hjb⟩ := exists_isometric_algEquiv_permuting_params hB
      (CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (CastChart.trdeg_finite_of_isFull Y.full) (Fin.append a Y.c)) Y.gauss₁ σ
    refine ⟨conjByIsometricEquiv Y.τ j hj σ hjL hjb, ⟨0, hN⟩, hasGroupLaw_conjByIsometricEquiv _ _ _ _ _ _ Y.grp.2.2, fun f hf => ?_, ?_⟩
    · rw [conjByIsometricEquiv_aut, GaussTorus.symm_apply_eq_self_of_apply_eq_self (hjL f (hsub f hf)), hfix f hf, hjL f (hsub f hf)]
    · rw [conjByIsometricEquiv_aut, GaussTorus.symm_apply_eq_self_of_apply_eq_self (hjL _ huL), hm, map_mul, map_add, map_one, hjL _ huL, hjb, hσ,
        Equiv.swap_apply_right, Fin.append_left]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
