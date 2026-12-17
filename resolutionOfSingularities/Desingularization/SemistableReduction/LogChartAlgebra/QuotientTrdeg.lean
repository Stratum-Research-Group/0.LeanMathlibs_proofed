import Desingularization.SemistableReduction.LogChartAlgebra.TrdegAlgebraicIndependence
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {R B : Subalgebra k K} {d : ℕ} {W : Fin d → K} (hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W) (hW : ∀ i, W i ∈ B)
  (p : Ideal B) (hpP : p.IsPrime) (hp : ∀ b : B, b ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R b)
include hres hW hpP hp

theorem algebraicIndependent_quotient_mk : AlgebraicIndependent k (fun i => Ideal.Quotient.mkₐ k p ⟨W i, hW i⟩) := by
  have := hpP
  rw [algebraicIndependent_iff]
  intro F hF
  by_contra hF0
  have hU := hres.1 F hF0
  rw [← MvPolynomial.comp_aeval_apply] at hF
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hp] at hF
  apply hF
  have : ((MvPolynomial.aeval (fun i => (⟨W i, hW i⟩ : B)) F : B) : K) = MvPolynomial.aeval W F := by
    rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]; rfl
  rw [this]; exact hU

theorem le_trdeg_fractionRing_quotient {d₂ : ℕ} (htr : Algebra.trdeg k (FractionRing (B ⧸ p)) = d₂) : d ≤ d₂ := by
  have := hpP
  have h1 := (algebraicIndependent_quotient_mk hres hW p hpP hp).map' (f := IsScalarTower.toAlgHom k (B ⧸ p) (FractionRing (B ⧸ p)))
    (IsFractionRing.injective (B ⧸ p) (FractionRing (B ⧸ p)))
  have h2 := h1.lift_cardinalMk_le_trdeg
  rw [htr] at h2
  simpa using h2
end

theorem trdeg_fractionRing_quotient_le_of_residueBasis {R A : Subalgebra k K} {d : ℕ} {W : Fin d → K} (hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R W)
    (hAR : A ≤ R) (hW : ∀ i, W i ∈ A) (p : Ideal A) [p.IsPrime] (hp : ∀ b : A, b ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R b)
    {d₁ : ℕ} (htr : Algebra.trdeg k (FractionRing (A ⧸ p)) = d₁) : d₁ ≤ d := by
  set Wb : Fin d → A ⧸ p := fun i => Ideal.Quotient.mkₐ k p ⟨W i, hW i⟩
  have hind : AlgebraicIndependent k Wb := algebraicIndependent_quotient_mk hres hW p inferInstance hp
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range Wb)) (A ⧸ p) := by
    constructor
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hq0, hq⟩ := hres.2 (f : K) (hAR f.2)
    have hnot : ¬ AlgebraicIndependent k (fun o : Option (Fin d) => o.elim (Ideal.Quotient.mk p f) Wb) := by
      intro hi
      apply hq0
      apply hi.eq_zero_of_aeval_eq_zero
      have e1 : (fun o : Option (Fin d) => o.elim (Ideal.Quotient.mk p f) Wb) =
          fun o => Ideal.Quotient.mkₐ k p (Option.elim o f fun i => (⟨W i, hW i⟩ : A)) := by
        funext o; cases o <;> rfl
      rw [e1, ← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hp]
      have e2 : ((MvPolynomial.aeval (fun o : Option (Fin d) => Option.elim o f fun i => (⟨W i, hW i⟩ : A)) q : A) : K)
          = MvPolynomial.aeval (fun o => Option.elim o (f : K) W) q := by
        rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
        have e3 : (fun o : Option (Fin d) => A.val (Option.elim o f fun i => (⟨W i, hW i⟩ : A))) =
            fun o => Option.elim o (f : K) W := by
          funext o; cases o <;> rfl
        rw [e3]
      rw [e2]; exact hq.2
    rw [AlgebraicIndependent.option_iff, not_and] at hnot
    have := hnot hind
    exact not_not.1 this
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := A ⧸ p) (s := Set.range Wb)
  rw [← trdeg_fractionRing, htr] at h1
  have h2 : Cardinal.lift.{0} (Cardinal.mk (Set.range Wb)) ≤ Cardinal.lift.{u} (Cardinal.mk (Fin d)) :=
    Cardinal.mk_range_le_lift
  have h3 := (Cardinal.lift_le.{0}.2 h1).trans h2
  simpa using h3

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
