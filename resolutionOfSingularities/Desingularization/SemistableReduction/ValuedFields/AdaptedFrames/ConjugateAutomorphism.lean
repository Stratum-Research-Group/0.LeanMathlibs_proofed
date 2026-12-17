import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictionRepresentation
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (A : GroupActionData U) (n : ℕ)

lemma nonempty_algEquiv : ∀ δ ∈ A.E n, algebraEquiv U δ := fun δ h => A.grp.iso δ (A.le n h)

lemma exists_conj {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (hfix : ∀ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U (A.E n) → residueRingAction U θ (A.grp.iso θ hθ) (reduction U y) = reduction U y)
    (y : residueSeriesRing U) : ∃ ε : A.E n, residueRingAction U θ (A.grp.iso θ hθ) (reduction U y) =
      residueRingAction U ε (nonempty_algEquiv U A n ε ε.2) (reduction U y) := by
  classical
  letI := (A.fin n).fintype
  set q := seriesCoefficientProjection U (A.E n) (A.fin n) (nonempty_algEquiv U A n) y with hq
  set qb := q.map (reduction U) with hqb
  have h0 : qb.eval (reduction U y) = 0 := by
    rw [hqb, Polynomial.eval_map, Polynomial.eval₂_at_apply, charpoly_eval, map_zero]
  have hmapθ : qb.map (residueRingAction U θ (A.grp.iso θ hθ)) = qb := by
    ext i
    rw [Polynomial.coeff_map, hqb, Polynomial.coeff_map]
    exact hfix _ (charpoly_coeff_mem U (A.E n) (A.fin n) (nonempty_algEquiv U A n) y i)
  have h1 : qb.eval (residueRingAction U θ (A.grp.iso θ hθ) (reduction U y)) = 0 := by
    rw [← hmapθ, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  have hprod : qb = ∏ δ : A.E n,
      (Polynomial.X - Polynomial.C (residueRingAction U δ (nonempty_algEquiv U A n δ δ.2) (reduction U y))) := by
    rw [hqb, hq, seriesCoefficientProjection, Polynomial.map_prod]
    congr 1
    funext δ
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, action_residue]
  rw [hprod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨ε, -, hε⟩ := h1
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hε
  exact ⟨ε, hε⟩

theorem mem_extension_of_fixes [Infinite (residue U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (hfix : ∀ y : residueSeriesRing U, (y : P) ∈ extensionCoefficient U (A.E n) → residueRingAction U θ (A.grp.iso θ hθ) (reduction U y) = reduction U y) :
    θ ∈ A.E n := by
  classical
  haveI : Finite (A.E n) := (A.fin n).to_subtype
  let r : residue U.K' → residueRing U := fun t => ∑ a : Fin U.M, residueFieldInclusion U t ^ (a : ℕ) * reduction U (seriesVariable U a)
  choose y hy using fun t => residue_surjective U (r t)
  choose ε hε using fun t => exists_conj U A n hθ hfix (y t)
  obtain ⟨ε₀, hinf⟩ := Finite.exists_infinite_fiber ε
  have hmθ : supNormBound U θ := A.grp.base θ hθ
  have hmε : supNormBound U ε₀ := A.grp.base ε₀ (A.le n ε₀.2)
  let d : Fin U.M → residueRing U := fun a => residueRingAction U θ (A.grp.iso θ hθ) (reduction U (seriesVariable U a)) -
    residueRingAction U ε₀ (nonempty_algEquiv U A n ε₀ ε₀.2) (reduction U (seriesVariable U a))
  let Q : Polynomial (residueRing U) := ∑ a : Fin U.M, Polynomial.C (d a) * Polynomial.X ^ (a : ℕ)
  have hQroot : ∀ t ∈ ε ⁻¹' {ε₀}, Q.IsRoot (residueFieldInclusion U t) := by
    intro t ht
    have ht' : ε t = ε₀ := ht
    have e := hε t
    rw [hy t, ht'] at e
    simp only [r, map_sum, map_mul, map_pow, action_algebraMap U (A.grp.iso θ hθ) hmθ,
      action_algebraMap U (nonempty_algEquiv U A n ε₀ ε₀.2) hmε] at e
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, d]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : (ε ⁻¹' {ε₀}).Infinite := Set.infinite_coe_iff.1 hinf
    have himg := hi.image (RingHom.injective (residueFieldInclusion U)).injOn
    refine himg.mono ?_
    rintro z ⟨t, ht, rfl⟩
    exact hQroot t ht
  have hd : ∀ a, d a = 0 := by
    intro a
    have := congrArg (fun q => Polynomial.coeff q (a : ℕ)) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (Fin.ext h.symm)
    · simp
  have hρ : representation U A θ = representation U A ε₀ := by
    apply hom_unique U
    intro a
    rw [← (hom_spec U A hθ).2, ← (hom_spec U A (A.le n ε₀.2)).2]
    have e : residueOfElement U (X a) = reduction U (seriesVariable U a) := by simp [residueOfElement]
    rw [e]
    exact sub_eq_zero.1 (hd a)
  rw [hom_injective U A hθ (A.le n ε₀.2) hρ]
  exact ε₀.2

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
