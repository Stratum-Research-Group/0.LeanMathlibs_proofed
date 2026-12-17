import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraPowerBounded
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedComposition
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedField F] {m : ℕ}

lemma hasSum_eval {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1) {c : MvPowerSeries (Fin m) E}
    (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) : HasSum (fun I => coeff I c * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) (evalAt a c) :=
  (MinimalTateAlgebra.summable_of_isRestricted ha hc).hasSum

lemma monomial_mem {S : Subring E} {a : Fin m → E} (haS : ∀ l, a l ∈ S) (I : Fin m →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I ∈ S := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  exact S.prod_mem fun l _ => S.pow_mem (haS l) _

lemma eval_mem {S : Subring E} (hS : IsClosed (S : Set E)) {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1)
    (haS : ∀ l, a l ∈ S) {c : MvPowerSeries (Fin m) E} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) (hcS : ∀ I, coeff I c ∈ S) :
    evalAt a c ∈ S :=
  hS.mem_of_tendsto (hasSum_eval ha hc) (Eventually.of_forall fun _ =>
    S.sum_mem fun I _ => S.mul_mem (hcS I) (monomial_mem haS I))

noncomputable def mapToLifted {S : Subring E} (f : S →+* F) (c : MvPowerSeries (Fin m) E)
    (hcS : ∀ I, coeff I c ∈ S) : MvPowerSeries (Fin m) F := fun I => f ⟨coeff I c, hcS I⟩

lemma coeff_map_series {S : Subring E} (f : S →+* F) (c : MvPowerSeries (Fin m) E)
    (hcS : ∀ I, coeff I c ∈ S) (I : Fin m →₀ ℕ) : coeff I (mapToLifted f c hcS) = f ⟨coeff I c, hcS I⟩ := rfl

lemma map_eval {S : Subring E} (hS : IsClosed (S : Set E)) (f : S →+* F)
    (hf : ∀ x, ‖f x‖ ≤ ‖(x : E)‖) {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1) (haS : ∀ l, a l ∈ S)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) (hcS : ∀ I, coeff I c ∈ S) :
    f ⟨evalAt a c, eval_mem hS ha haS hc hcS⟩ =
      evalAt (fun l => f ⟨a l, haS l⟩) (mapToLifted f c hcS) := by
  set t : (Fin m →₀ ℕ) → S := fun I => ⟨coeff I c, hcS I⟩ * ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I, monomial_mem haS I⟩ with ht
  have h1 : HasSum t ⟨evalAt a c, eval_mem hS ha haS hc hcS⟩ := by
    rw [← Topology.IsInducing.subtypeVal.hasSum_iff (g := S.subtype)]
    exact hasSum_eval ha hc
  have hcont : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [one_mul]; exact hf x
  have h2 := h1.map f hcont
  rw [← h2.tsum_eq, eval_eq_tsum]
  congr 1
  funext I
  simp only [Function.comp_apply, ht, map_mul, coeff_map_series]
  congr 1
  have hm : (⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I, monomial_mem haS I⟩ : S) = ∏ l ∈ I.support, (⟨a l, haS l⟩ : S) ^ I l := by
    apply Subtype.ext; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  rw [hm, map_prod]
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← map_pow]

lemma eval_map (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) :
    f (evalAt a c) = evalAt (fun l => f (a l)) (map f c) := by
  have hcont : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [one_mul]; exact hf x
  have h2 := (hasSum_eval ha hc).map f hcont
  rw [← h2.tsum_eq, eval_eq_tsum]
  congr 1; funext I
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow, coeff_map]

end

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F] [IsUltrametricDist F]

lemma residue_mk_le (f : E →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (residue E) ≤ Cardinal.mk (residue F) := by
  let g : stalk E →+* stalk F := (f.comp (stalk E).toSubring.subtype).codRestrict (stalk F).toSubring
    (fun x => mem_integers.2 (by simp only [RingHom.coe_comp, Function.comp_apply, hf]; exact mem_integers.1 x.2))
  have hmax : IsLocalRing.maximalIdeal (stalk E) ≤ (IsLocalRing.maximalIdeal (stalk F)).comap g := by
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integers_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integers_iff] at hx
    change ¬ ‖f (x : E)‖ = 1
    rw [hf]; exact hx
  let h : residue E →+* residue F := Ideal.quotientMap _ g hmax
  exact Cardinal.mk_le_of_injective h.injective

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
