import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.RestrictedPowerSeriesExpansion
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.AdicCompletionRepresentative
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionSolution
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TateExpansion

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_le_of_hasSum_of_norm_le {ι : Type*} {f : ι → F} {a : F} (hf : HasSum f a) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖f i‖ ≤ r) : ‖a‖ ≤ r := by
  have hmem : a ∈ Metric.closedBall (0 : F) r :=
    Metric.isClosed_closedBall.mem_of_tendsto hf (Eventually.of_forall fun s => by
      simpa using Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sum_le_of_le s f hr fun i _ => h i)
  simpa using hmem

theorem tendsto_cofinite_zero_of_uniform_approx {ι : Type*} (c : ι → F) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, ∃ s : Finset ι, ∀ d ∉ s, ‖c d‖ ≤ ε n) : Tendsto c cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨n, hn⟩ := (hε.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨s, hs⟩ := hp n
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with d hd
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hs d hd) hn

noncomputable def monomialValue {e : ℕ} (σ : Fin e → F) (d : Fin e →₀ ℕ) : F := ∏ i, σ i ^ d i

theorem norm_monomialValue_le_one {e : ℕ} (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (d : Fin e →₀ ℕ) : ‖monomialValue σ d‖ ≤ 1 := by
  unfold monomialValue
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hσ i)

variable [CompleteSpace F]

theorem summable_mul_monomialValue {e : ℕ} (c : (Fin e →₀ ℕ) → F) (hc : Tendsto c cofinite (𝓝 0)) (σ : Fin e → F)
    (hσ : ∀ i, ‖σ i‖ ≤ 1) : Summable fun d => c d * monomialValue σ d := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine squeeze_zero_norm (fun d => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hc)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_monomialValue_le_one σ hσ d)

theorem tendsto_zero_and_hasSum_of_uniform_approx {e : ℕ} (c : (Fin e →₀ ℕ) → F) (v : (Fin e → F) → F) (ε : ℕ → ℝ)
    (hε0 : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0)) (p : ℕ → (Fin e →₀ ℕ) → F)
    (sp : ℕ → Finset (Fin e →₀ ℕ)) (hsp : ∀ n d, d ∉ sp n → p n d = 0)
    (hc : ∀ n d, ‖c d - p n d‖ ≤ ε n)
    (hv : ∀ n (σ : Fin e → F), (∀ i, ‖σ i‖ ≤ 1) → ‖(∑ d ∈ sp n, p n d * monomialValue σ d) - v σ‖ ≤ ε n) :
    Tendsto c cofinite (𝓝 0) ∧
      ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c d * ∏ i, σ i ^ d i) (v σ) := by
  have hdec : Tendsto c cofinite (𝓝 0) := tendsto_cofinite_zero_of_uniform_approx c ε hε fun n =>
    ⟨sp n, fun d hd => by
      have := hc n d
      rwa [hsp n d hd, sub_zero] at this⟩
  refine ⟨hdec, fun σ hσ => ?_⟩
  have hs := summable_mul_monomialValue c hdec σ hσ
  have key : ∀ n, ‖(∑' d, c d * monomialValue σ d) - v σ‖ ≤ ε n := by
    intro n
    have h1 : HasSum (fun d => c d * monomialValue σ d - p n d * monomialValue σ d)
        ((∑' d, c d * monomialValue σ d) - ∑ d ∈ sp n, p n d * monomialValue σ d) := by
      refine hs.hasSum.sub ?_
      exact hasSum_sum_of_ne_finset_zero fun d hd => by rw [hsp n d hd, zero_mul]
    have h2 : ‖(∑' d, c d * monomialValue σ d) - ∑ d ∈ sp n, p n d * monomialValue σ d‖ ≤ ε n :=
      norm_le_of_hasSum_of_norm_le h1 (hε0 n) fun d => by
        rw [← sub_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialValue_le_one σ hσ d)).trans (hc n d)
    have : (∑' d, c d * monomialValue σ d) - v σ = ((∑' d, c d * monomialValue σ d) - ∑ d ∈ sp n, p n d * monomialValue σ d) +
        ((∑ d ∈ sp n, p n d * monomialValue σ d) - v σ) := by ring
    rw [this]
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_add_le_of_le h2 (hv n σ hσ)
  have hz : (∑' d, c d * monomialValue σ d) - v σ = 0 := by
    refine norm_le_zero_iff.1 (ge_of_tendsto hε (Eventually.of_forall key))
  have : (∑' d, c d * monomialValue σ d) = v σ := sub_eq_zero.1 hz
  rw [← this]
  exact hs.hasSum

section

theorem norm_eval₂Hom_le_of_norm_coeff_le {A : Type u} [CommRing A] {e : ℕ} (π : A →+* F) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (b : MvPolynomial (Fin e) A) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ d, ‖π (b.coeff d)‖ ≤ r) :
    ‖eval₂Hom π σ b‖ ≤ r := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.norm_sum_le_of_le _ _ hr fun d _ => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (hb d)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hσ i)

theorem coeff_mem_pow_of_mem_map_C_pow {A : Type u} [CommRing A] {e : ℕ} (I₀ : Ideal A) (n : ℕ) (b : MvPolynomial (Fin e) A)
    (hb : b ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) (d : Fin e →₀ ℕ) : b.coeff d ∈ I₀ ^ n := by
  rw [← Ideal.map_pow] at hb
  exact mem_map_C_iff.1 hb d

end

section

open Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A]

theorem exists_solution_withResidue_of_differentialAt_surjective (I : Ideal A) {σ ρ : Type} [Fintype σ] [Fintype ρ] (nn : ρ → ℕ) (arg : ∀ l, Fin (nn l) → σ)
    (φ : ∀ l, MvPowerSeries (Fin (nn l)) κ) (G : σ → MvPolynomial (σ ⊕ ρ) A) (y₀ : σ → A)
    (harg : ∀ l i, y₀ (arg l i) ∈ I)
    (hG : ∀ j, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j) ∈ I)
    (hT : ∀ t : σ → A, ∃ v : σ → A, ∀ j, differentialAt (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j)
      (Sum.elim v fun l => ∑ i, algebraMap κ A (φ l (Finsupp.single i 1)) * v (arg l i)) - t j ∈ I) :
    ∃ y : (A →+* F) → σ → F,
      (∀ Q : MvPolynomial (σ ⊕ ρ) A, HenselianFunctions.IsPresentedFunctionWithResidue κ I (fun π => eval₂ π (valuesWithPlaceholders nn arg φ π (y π)) Q)
        (aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) Q)) ∧
      ∀ π, IsAdmissible I π → (∀ j, eval₂ π (valuesWithPlaceholders nn arg φ π (y π)) (G j) = 0) ∧ (∀ a, ‖y π a - π (y₀ a)‖ < 1) ∧
        ∀ y' : σ → F, (∀ j, eval₂ π (valuesWithPlaceholders nn arg φ π y') (G j) = 0) → (∀ a, ‖y' a - π (y₀ a)‖ < 1) → y' = y π := by
  classical
  let em := Fintype.equivFin σ
  let er := Fintype.equivFin ρ
  let f : σ ⊕ ρ → Fin (Fintype.card σ) ⊕ Fin (Fintype.card ρ) := Sum.map em er
  have hR : (Sum.elim (y₀ ∘ em.symm) fun l => algebraMap κ A (φ (er.symm l) 0)) ∘ f =
      Sum.elim y₀ fun l => algebraMap κ A (φ l 0) := by
    funext x
    rcases x with x | l
    · simp [f]
    · exact congrArg (fun l' => algebraMap κ A (φ l' 0)) (er.symm_apply_apply l)
  let P : HenselianFunctions.ImplicitPresentation κ I :=
    { m := Fintype.card σ
      r := Fintype.card ρ
      n := fun l => nn (er.symm l)
      arg := fun l i => em (arg (er.symm l) i)
      φ := fun l => φ (er.symm l)
      G := fun j => rename f (G (em.symm j))
      y₀ := y₀ ∘ em.symm
      harg := fun l i => by simpa using harg _ i
      hG := fun j => by rw [aeval_rename, hR]; exact hG _
      hJ := by
        refine exists_mul_det_sub_one_mem_of_surjective_mod I _ fun t => ?_
        obtain ⟨v, hv⟩ := hT (t ∘ em)
        refine ⟨v ∘ em.symm, fun j => ?_⟩
        rw [jacobian_mulVec_eq_differentialAt, differentialAt_rename, hR]
        have h2 : (Sum.elim (v ∘ em.symm) fun l => ∑ i, algebraMap κ A (φ (er.symm l) (Finsupp.single i 1)) *
            (v ∘ em.symm) (em (arg (er.symm l) i))) ∘ f =
            Sum.elim v fun l => ∑ i, algebraMap κ A (φ l (Finsupp.single i 1)) * v (arg l i) := by
          funext x
          rcases x with x | l
          · simp [f]
          · simp only [f, Function.comp_apply, Sum.map_inr, Sum.elim_inr, Equiv.symm_apply_apply]
            exact congrArg (fun l' => ∑ i, algebraMap κ A (φ l' (Finsupp.single i 1)) * v (arg l' i))
              (er.symm_apply_apply l)
        rw [h2]
        simpa using hv (em.symm j) }
  have hV : ∀ (π : A →+* F) (y : Fin P.m → F), (Sum.elim y (P.seriesValue π y)) ∘ f = valuesWithPlaceholders nn arg φ π (y ∘ em) := by
    intro π y
    funext x
    rcases x with x | l
    · rfl
    · exact congrArg (fun l' => ∑' d : Fin (nn l') →₀ ℕ, π (algebraMap κ A (φ l' d)) * ∏ i, y (em (arg l' i)) ^ d i)
        (er.symm_apply_apply l)
  have hS : ∀ π : A →+* F, IsAdmissible I π → ∃! y, P.IsSolutionAt π y := fun π hπ => UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
  let sol : (A →+* F) → Fin P.m → F := fun π => if h : IsAdmissible I π then (hS π h).exists.choose else 0
  have hsol : ∀ π, IsAdmissible I π → P.IsSolutionAt π (sol π) := fun π h => by
    simp only [sol, h, dif_pos]
    exact (hS π h).exists.choose_spec
  refine ⟨fun π => sol π ∘ em, fun Q => ⟨P, rename f Q, ?_, fun π hπ y hy => ?_⟩,
    fun π hπ => ⟨fun j => ?_, fun a => ?_, fun y' h1 h2 => ?_⟩⟩
  · rw [aeval_rename, hR, sub_self]; exact I.zero_mem
  · rw [eval₂_rename, hV, (hS π hπ).unique hy (hsol π hπ)]
  · have := (hsol π hπ).1 (em j)
    rw [show P.G (em j) = rename f (G (em.symm (em j))) from rfl, eval₂_rename, hV, Equiv.symm_apply_apply] at this
    exact this
  · simpa [P] using (hsol π hπ).2 (em a)
  · have hs' : P.IsSolutionAt π (y' ∘ em.symm) := by
      refine ⟨fun j => ?_, fun a => ?_⟩
      · show eval₂ π (Sum.elim (y' ∘ em.symm) (P.seriesValue π (y' ∘ em.symm))) (rename f (G (em.symm j))) = 0
        rw [eval₂_rename, hV]
        have : (y' ∘ em.symm) ∘ em = y' := by funext x; simp
        rw [this]; exact h1 _
      · simpa [P] using h2 (em.symm a)
    have := (hS π hπ).unique hs' (hsol π hπ)
    funext x
    have hx := congrFun this (em x)
    simpa using hx

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TateExpansion
