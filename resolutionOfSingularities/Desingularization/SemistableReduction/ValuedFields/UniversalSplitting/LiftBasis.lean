import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PrimitivePowerSeries
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {σ : Type} [Fintype σ] [LinearOrder σ] {A : Type*} [Field A]

def liftBasis (B : Subfield Q) (S : MvPowerSeries σ Q) (h : ∀ I, coeff I S ∈ B) : MvPowerSeries σ B :=
  fun I => ⟨coeff I S, h I⟩

lemma coeff_lift (B : Subfield Q) (S : MvPowerSeries σ Q) (h : ∀ I, coeff I S ∈ B) (I : σ →₀ ℕ) :
    coeff I (liftBasis B S h) = ⟨coeff I S, h I⟩ := rfl

lemma lift_eq (B : Subfield Q) {S : MvPowerSeries σ Q} (h : ∀ I, coeff I S ∈ B)
    {f : MvPowerSeries σ B} (hf : map B.subtype f = S) : liftBasis B S h = f := by
  subst hf
  ext I
  rw [coeff_lift]
  exact MvPowerSeries.coeff_map _ _ _

lemma hasBoundedCoeffs_lift (B : Subfield Q) {S : MvPowerSeries σ Q} (h : ∀ I, coeff I S ∈ B) (hS : IsBounded S) :
    IsBounded (liftBasis B S h) := by
  obtain ⟨C, hC⟩ := hS
  exact ⟨C, fun I => by rw [coeff_lift]; exact hC I⟩

lemma supNorm_lift (B : Subfield Q) {S : MvPowerSeries σ Q} (h : ∀ I, coeff I S ∈ B) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (liftBasis B S h) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm S := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  congr 1

lemma map_mem_integralSubring (B : Subfield Q) (f : {f : MvPowerSeries σ B // IsBounded f}) :
    map B.subtype f.1 ∈ goodReductionSet B := by
  obtain ⟨C, hC⟩ := f.2
  exact ⟨⟨C, fun I => by rw [MvPowerSeries.coeff_map]; exact hC I⟩,
    fun I => by rw [MvPowerSeries.coeff_map]; exact (coeff I f.1).2⟩

theorem isPrimitive_powerSeries_sub (B : Subfield Q) (N : Set Q) (ζ : {f : MvPowerSeries σ B // IsBounded f} → Q)
    (hadd : ∀ f g h : {f : MvPowerSeries σ B // IsBounded f}, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
    (hmul : ∀ f g h : {f : MvPowerSeries σ B // IsBounded f}, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
    (hiso : ∀ f, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f.1)
    (hcst : ∀ (c : B) (f : {f : MvPowerSeries σ B // IsBounded f}), f.1 = MvPowerSeries.C c → ζ f = c)
    (hden : ∀ x ∈ N, ∃ f g, ‖x - ζ f / ζ g‖ < 1)
    (ι la : A →+* Q) (hnorm : ∀ a, ‖la a‖ = ‖ι a‖) (hιB : ∀ a, ι a ∈ B)
    (Λ : A → {f : MvPowerSeries σ B // IsBounded f}) (hΛζ : ∀ a, ζ (Λ a) = la a)
    (hΛ0 : ∀ a, ((constantCoeff (Λ a).1 : B) : Q) = ι a) (hΛle : ∀ a I, ‖((coeff I (Λ a).1 : B) : Q)‖ ≤ ‖ι a‖)
    (hnorms : ∀ r : ℝ, 0 < r → r < 1 → ∃ a ∈ B, ‖a‖ = r)
    (hbig : ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (residueFieldMap B.subtype) (restriction u))
    (hB : PrimitiveElementData ι B) : PrimitiveElementData la N := by
  classical
  let L : (S : MvPowerSeries σ Q) → S ∈ goodReductionSet B → {f : MvPowerSeries σ B // IsBounded f} :=
    fun S h => ⟨liftBasis B S h.2, hasBoundedCoeffs_lift B h.2 h.1⟩
  have hmapL : ∀ S (h : S ∈ goodReductionSet B), map B.subtype (L S h).1 = S := fun S h => by
    ext I; rw [MvPowerSeries.coeff_map]; rfl
  have hLmap : ∀ (f : {f : MvPowerSeries σ B // IsBounded f}) (h : map B.subtype f.1 ∈ goodReductionSet B),
      L _ h = f := fun f h => Subtype.ext (lift_eq B h.2 rfl)
  let ζQ : MvPowerSeries σ Q → Q := fun S => if h : S ∈ goodReductionSet B then ζ (L S h) else 0
  have hζQ : ∀ S (h : S ∈ goodReductionSet B), ζQ S = ζ (L S h) := fun S h => dif_pos h
  have hζmap : ∀ f : {f : MvPowerSeries σ B // IsBounded f}, ζQ (map B.subtype f.1) = ζ f := fun f => by
    rw [hζQ _ (map_mem_integralSubring B f), hLmap f (map_mem_integralSubring B f)]
  refine isPrimitive_powerSeries B N ζQ ?_ ?_ ?_ ?_ ?_ ι la hnorm hιB (fun a => map B.subtype (Λ a).1)
    (fun a => map_mem_integralSubring B (Λ a)) (fun a => by rw [hζmap, hΛζ]) ?_ ?_ hnorms hbig hB
  · intro S hS T hT
    rw [hζQ _ hS, hζQ _ hT, hζQ _ ((goodReductionSet B).add_mem hS hT)]
    exact hadd (L S hS) (L T hT) _ (lift_eq B _ (by rw [map_add, hmapL S hS, hmapL T hT]))
  · intro S hS T hT
    rw [hζQ _ hS, hζQ _ hT, hζQ _ ((goodReductionSet B).mul_mem hS hT)]
    exact hmul (L S hS) (L T hT) _ (lift_eq B _ (by rw [map_mul, hmapL S hS, hmapL T hT]))
  · intro c hc
    rw [hζQ _ (C_mem_integralSubring B hc)]
    exact hcst ⟨c, hc⟩ _ (lift_eq B _ (by rw [MvPowerSeries.map_C]; rfl))
  · intro S hS
    rw [hζQ _ hS, hiso]
    exact supNorm_lift B hS.2
  · intro x hx
    obtain ⟨f, g, hfg⟩ := hden x hx
    exact ⟨_, map_mem_integralSubring B f, _, map_mem_integralSubring B g, by rw [hζmap, hζmap]; exact hfg⟩
  · intro a
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    exact hΛ0 a
  · intro a I
    rw [MvPowerSeries.coeff_map]
    exact hΛle a I

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
