import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.BaseMinimalPolynomial
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesAlgClosed
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

lemma charP_subfield {H : Type u} [Field H] (S : Subfield H) (p : ℕ) [CharP H p] : CharP S p :=
  ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff H p n]
    constructor
    · intro h; have := congrArg Subtype.val h; simpa using this
    · intro h; exact Subtype.ext (by simpa using h)⟩

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {p : ℕ}
  [Fact p.Prime] [CharP H p] {P K' Kc : Subfield H} {m : ℕ} {w : Fin m → H}
  (hU : HullDynamics.universalExtension.{u}) (hmaxi : HullDynamics.IsMaximallyComplete P) (hK'P : K' ≤ P) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K')
  (hcard1 : #K' < #(residue P)) (hcard2 : ℵ₀ < #(residue P)) (hG : AffineSemistableModels.GaussLemma P w)
  (hKc : (Kc : Set H) = closure (AffineSemistableModels.Rationality K' w : Set H)) {Pc : Subfield H}
  (hPc : (Pc : Set H) = closure (AffineSemistableModels.Rationality P w : Set H))

include hG in
lemma coeff_invariant (z : Pc) (cz : MvPowerSeries (Fin m) P) (hcz : IsRestricted cz)
    (hz : evalAt w (MvPowerSeries.map P.subtype cz) = z) (τ : P ≃+* P) (hτ : MemGamma P K' τ)
    (hfix : hatEquiv hG Pc hPc τ hτ z = z) (I : Fin m →₀ ℕ) :
    τ (MvPowerSeries.coeff I cz) = MvPowerSeries.coeff I cz := by
  have e : z = ⟨_, tateAlgebra_mem_closedSubfield hG Pc hPc cz hcz⟩ := Subtype.ext hz.symm
  rw [e, extendedMap_tateAlgebra hG Pc hPc τ hτ cz hcz] at hfix
  have h1 := congrArg Subtype.val hfix
  have h2 := tateAlgebra_expansion_unique P w hG (isRestricted_subtype _ (isRestricted_twist τ hτ.1 cz hcz))
    (isRestricted_subtype cz hcz) (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _)
    (fun J => by rw [MvPowerSeries.coeff_map]; exact Subtype.prop _) h1
  have h3 := congrArg (MvPowerSeries.coeff I) h2
  simp only [MvPowerSeries.coeff_map] at h3
  exact Subtype.ext h3

include hU hmaxi hK'P hsph hcard1 hcard2 hG hKc in
lemma exists_invariant_approx_tate (z : Pc) (hzT : (z : H) ∈ tateAlgebra P w hG.1)
    (hfix : ∀ τ (hτ : MemGamma P K' τ), hatEquiv hG Pc hPc τ hτ z = z) :
    ∀ ε > (0 : ℝ), ∃ a ∈ radical p Kc, ‖(z : H) - a‖ < ε := by
  classical
  intro ε hε
  obtain ⟨cz, hcz, hcz1, hz⟩ := polynomial_of_mem_tateAlgebra hzT
  let _ : Algebra K' P := (Subfield.inclusion hK'P).toAlgebra
  have : CompleteSpace K' := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hsph
  have : CharP P p := charP_subfield P p
  have hfixI : ∀ I, ∀ g : P ≃+* P, HullDynamics.iso g →
      (∀ c : K', g (algebraMap K' P c) = algebraMap K' P c) →
      g (MvPowerSeries.coeff I cz) = MvPowerSeries.coeff I cz := by
    intro I g hg hgK
    have hΓ : MemGamma P K' g := ⟨fun c => hg c, fun c hc => by
      have := hgK ⟨c, hc⟩
      exact congrArg Subtype.val this⟩
    exact coeff_invariant hG hPc z cz hcz hz g hΓ (hfix g hΓ) I
  have happ : ∀ I, ∃ t ∈ radical p (algebraMap K' P).fieldRange,
      ‖MvPowerSeries.coeff I cz - t‖ ≤ ε / 2 := fun I =>
    exists_invariant_approximation hU hmaxi hcard1 hcard2 (fun c => rfl) _ (hfixI I) (ε / 2) (by positivity)
  choose t ht hte using happ
  have hε2 : 0 < ε / 2 := by positivity
  set S := (hcz (ε / 2) hε2).toFinset
  refine ⟨∑ I ∈ S, ((t I : P) : H) * weightIdeal w I, ?_, ?_⟩
  · have hwKc : ∀ j, w j ∈ Kc := fun j => by
      rw [← SetLike.mem_coe, hKc]
      exact subset_closure (le_sup_right (a := K') (Subfield.subset_closure ⟨j, rfl⟩))
    have hK'Kc : K' ≤ Kc := fun c hc => by
      rw [← SetLike.mem_coe, hKc]; exact subset_closure (le_sup_left (b := Subfield.closure _) hc)
    refine (radical p Kc).sum_mem fun I _ => (radical p Kc).mul_mem ?_ ?_
    · obtain ⟨e, k, hk⟩ := ht I
      refine ⟨e, ?_⟩
      have : ((t I : P) : H) ^ p ^ e = (k : H) := by
        rw [← SubmonoidClass.coe_pow]; exact congrArg Subtype.val hk.symm
      rw [this]; exact hK'Kc k.2
    · apply le_radical
      unfold weightIdeal Finsupp.prod
      exact Kc.prod_mem fun j _ => Kc.pow_mem (hwKc j) _
  · have hw := hG.1
    have hs := summable_terms hw (isRestricted_subtype cz hcz)
    have htail : ‖(z : H) - ∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * weightIdeal w I‖ ≤ ε / 2 := by
      rw [← hz, eval_eq_tsum]
      have := norm_tsum_sub_sum_le hs S hε2.le (fun I hI => by
        rw [Set.Finite.mem_toFinset] at hI
        simp only [Set.mem_ofPred_eq, not_le] at hI
        rw [MvPowerSeries.coeff_map, norm_mul]
        calc ‖((MvPowerSeries.coeff I cz : P) : H)‖ * ‖weightIdeal w I‖
            ≤ ‖((MvPowerSeries.coeff I cz : P) : H)‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_term_le hw I) (norm_nonneg _)
          _ ≤ ε / 2 := by rw [mul_one]; exact hI.le)
      simpa [MvPowerSeries.coeff_map] using this
    have hdiff : ‖∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * weightIdeal w I -
        ∑ I ∈ S, ((t I : P) : H) * weightIdeal w I‖ ≤ ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      apply norm_sum_le_const _ _ hε2.le
      intro I _
      rw [← sub_mul, norm_mul]
      calc ‖((MvPowerSeries.coeff I cz : P) : H) - ((t I : P) : H)‖ * ‖weightIdeal w I‖
          ≤ (ε / 2) * 1 := mul_le_mul (hte I) (norm_term_le hw I) (norm_nonneg _) hε2.le
        _ = ε / 2 := mul_one _
    have e : (z : H) - ∑ I ∈ S, ((t I : P) : H) * weightIdeal w I =
        ((z : H) - ∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * weightIdeal w I) +
        (∑ I ∈ S, ((MvPowerSeries.coeff I cz : P) : H) * weightIdeal w I -
          ∑ I ∈ S, ((t I : P) : H) * weightIdeal w I) := by ring
    rw [e]
    calc _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ε / 2 := max_le htail hdiff
      _ < ε := by linarith

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields
