import Desingularization.SemistableReduction.StableCharts.SmallValueIdeal
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts MvPolynomial

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_maximalIdeal_generators_card_eq_height {κ : Type} [Finite κ] (u : κ → Ω) (hu : AlgebraicIndependent k u)
    (hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1) :
    ∃ (d : ℕ) (z : Fin d → Ω), (∀ i, z i ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)) ∧ w (z i) < 1) ∧
      (∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)), w f < 1 →
        MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u))) z f) ∧
      (d : ℕ∞) = (smallValueIdeal w u hS).height := by
  classical
  set S := Algebra.adjoin k (Set.range u) with hSdef
  haveI : IsLocalRing (localizationAtCenterSubalgebra w S) := isLocalRing_centerSubalgebra hS
  have huS : ∀ i, u i ∈ localizationAtCenterSubalgebra w S := fun i => le_localizationAtCenterSubalgebra S (Algebra.subset_adjoin ⟨i, rfl⟩)
  let u' : κ → localizationAtCenterSubalgebra w S := fun i => ⟨u i, huS i⟩
  letI : Algebra (MvPolynomial κ k) (localizationAtCenterSubalgebra w S) := (aeval (R := k) u').toRingHom.toAlgebra
  have hal : ∀ F, ((algebraMap (MvPolynomial κ k) (localizationAtCenterSubalgebra w S) F : localizationAtCenterSubalgebra w S) : Ω) = aeval u F :=
    fun F => RegularChartDimension.coe_aeval_mk _ u huS F
  have hsurj : ∀ f ∈ S, ∃ F, ((algebraMap (MvPolynomial κ k) (localizationAtCenterSubalgebra w S) F : localizationAtCenterSubalgebra w S) : Ω) = f := by
    intro f hf
    rw [hSdef, ← MvPolynomial.aeval_range] at hf
    obtain ⟨F, rfl⟩ := hf
    exact ⟨F, hal F⟩
  have hinj : Function.Injective (algebraMap (MvPolynomial κ k) (localizationAtCenterSubalgebra w S)) := by
    intro F G h
    have h' := congrArg (fun g : localizationAtCenterSubalgebra w S => (g : Ω)) h
    simp only [hal] at h'
    exact hu h'
  set p := (IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S)).comap
    (algebraMap (MvPolynomial κ k) (localizationAtCenterSubalgebra w S)) with hp
  have hloc : IsLocalization.AtPrime (localizationAtCenterSubalgebra w S) p := isLocalization_centerSubalgebra_atPrime hS hsurj hinj
  have hcomap : p = smallValueIdeal w u hS := by
    ext F
    rw [hp, Ideal.mem_comap, mem_maximalIdeal_centerSubalgebra_iff hS, hal, mem_smallValueIdeal_iff]
  haveI : IsRegularLocalRing (localizationAtCenterSubalgebra w S) := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (localizationAtCenterSubalgebra w S)).toRingEquiv
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAtCenterSubalgebra w S)
  have hsp := IsRegularLocalRing.spanFinrank_maximalIdeal (R := localizationAtCenterSubalgebra w S)
  obtain ⟨T, hTcard, hTspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S)))
  let e := T.equivFin
  refine ⟨T.card, fun i => ((e.symm i : T) : localizationAtCenterSubalgebra w S), fun i => ⟨(e.symm i : T).1.2, ?_⟩, ?_, ?_⟩
  · rw [← mem_maximalIdeal_centerSubalgebra_iff hS, ← hTspan]
    exact Submodule.subset_span (e.symm i).2
  · intro f hf hf1
    have hm : (⟨f, hf⟩ : localizationAtCenterSubalgebra w S) ∈ Submodule.span (localizationAtCenterSubalgebra w S) (T : Set (localizationAtCenterSubalgebra w S)) := by
      rw [hTspan, mem_maximalIdeal_centerSubalgebra_iff hS]
      exact hf1
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 hm
    refine ⟨fun i => ((c (e.symm i) : localizationAtCenterSubalgebra w S) : Ω), fun i => (c (e.symm i)).2, ?_⟩
    have h' := congrArg (fun g : localizationAtCenterSubalgebra w S => (g : Ω)) hc
    simp only [smul_eq_mul] at h'
    rw [← h', ← e.symm.sum_comp]
    simp
  · rw [← hcomap, hTcard]
    have h2 : ((IsLocalRing.maximalIdeal (localizationAtCenterSubalgebra w S)).spanFinrank : WithBot ℕ∞) =
        (p.height : WithBot ℕ∞) := by
      rw [hsp, hdim]
    exact_mod_cast h2

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
