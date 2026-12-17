import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralTateSubring
import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [NormedField F] {m : ℕ}

lemma hasSum_evalTsum {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1) {c : MvPowerSeries (Fin m) E}
    (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : HasSum (fun I => coeff I c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) (Desingularization.NonarchimedeanAnalysis.evalTsum a c) :=
  (TateFractionField.summable_coeff_mul_monomialEval_of_isRestricted ha hc).hasSum

lemma monomialEval_mem {S : Subring E} {a : Fin m → E} (haS : ∀ l, a l ∈ S) (I : Fin m →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I ∈ S := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact S.prod_mem fun l _ => S.pow_mem (haS l) _

lemma evalTsum_mem_of_isClosed {S : Subring E} (hS : IsClosed (S : Set E)) {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1)
    (haS : ∀ l, a l ∈ S) {c : MvPowerSeries (Fin m) E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcS : ∀ I, coeff I c ∈ S) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a c ∈ S :=
  hS.mem_of_tendsto (hasSum_evalTsum ha hc) (Eventually.of_forall fun _ =>
    S.sum_mem fun I _ => S.mul_mem (hcS I) (monomialEval_mem haS I))

noncomputable def mapSubringCoeffs {S : Subring E} (f : S →+* F) (c : MvPowerSeries (Fin m) E)
    (hcS : ∀ I, coeff I c ∈ S) : MvPowerSeries (Fin m) F := fun I => f ⟨coeff I c, hcS I⟩

lemma coeff_mapSubringCoeffs {S : Subring E} (f : S →+* F) (c : MvPowerSeries (Fin m) E)
    (hcS : ∀ I, coeff I c ∈ S) (I : Fin m →₀ ℕ) : coeff I (mapSubringCoeffs f c hcS) = f ⟨coeff I c, hcS I⟩ := rfl

lemma map_evalTsum_of_mem_subring {S : Subring E} (hS : IsClosed (S : Set E)) (f : S →+* F)
    (hf : ∀ x, ‖f x‖ ≤ ‖(x : E)‖) {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1) (haS : ∀ l, a l ∈ S)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcS : ∀ I, coeff I c ∈ S) :
    f ⟨Desingularization.NonarchimedeanAnalysis.evalTsum a c, evalTsum_mem_of_isClosed hS ha haS hc hcS⟩ =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => f ⟨a l, haS l⟩) (mapSubringCoeffs f c hcS) := by
  set t : (Fin m →₀ ℕ) → S := fun I => ⟨coeff I c, hcS I⟩ * ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I, monomialEval_mem haS I⟩ with ht
  have h1 : HasSum t ⟨Desingularization.NonarchimedeanAnalysis.evalTsum a c, evalTsum_mem_of_isClosed hS ha haS hc hcS⟩ := by
    rw [← Topology.IsInducing.subtypeVal.hasSum_iff (g := S.subtype)]
    exact hasSum_evalTsum ha hc
  have hcont : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [one_mul]; exact hf x
  have h2 := h1.map f hcont
  rw [← h2.tsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1
  funext I
  simp only [Function.comp_apply, ht, map_mul, coeff_mapSubringCoeffs]
  congr 1
  have hm : (⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I, monomialEval_mem haS I⟩ : S) = ∏ l ∈ I.support, (⟨a l, haS l⟩ : S) ^ I l := by
    apply Subtype.ext; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  rw [hm, map_prod]
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← map_pow]

lemma map_evalTsum (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) {a : Fin m → E} (ha : ∀ l, ‖a l‖ ≤ 1)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    f (Desingularization.NonarchimedeanAnalysis.evalTsum a c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => f (a l)) (map f c) := by
  have hcont : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [one_mul]; exact hf x
  have h2 := (hasSum_evalTsum ha hc).map f hcont
  rw [← h2.tsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow, coeff_map]

end

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F] [IsUltrametricDist F]

lemma mk_normResidueField_le_of_isometry (f : E →+* F) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField E) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField F) := by
  let g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F := (f.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).toSubring.subtype).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).toSubring
    (fun x => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by simp only [RingHom.coe_comp, Function.comp_apply, hf]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2))
  have hmax : IsLocalRing.maximalIdeal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) ≤ (IsLocalRing.maximalIdeal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)).comap g := by
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff] at hx
    change ¬ ‖f (x : E)‖ = 1
    rw [hf]; exact hx
  let h : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F := Ideal.quotientMap _ g hmax
  exact Cardinal.mk_le_of_injective h.injective

end
end Desingularization.LogResolution.DeckTransformations.BoundedPointExtension
