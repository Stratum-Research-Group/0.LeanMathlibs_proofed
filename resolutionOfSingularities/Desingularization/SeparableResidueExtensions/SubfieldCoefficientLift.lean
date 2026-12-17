import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SeparableResidueExtensions.SimpleRootsNearRangeSeries
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {σ : Type} [Fintype σ] [LinearOrder σ] {A : Type*} [Field A]

def liftToSubfieldCoeffs (B : Subfield Q) (S : MvPowerSeries σ Q) (h : ∀ I, coeff I S ∈ B) : MvPowerSeries σ B :=
  fun I => ⟨coeff I S, h I⟩

lemma coeff_liftToSubfieldCoeffs (B : Subfield Q) (S : MvPowerSeries σ Q) (h : ∀ I, coeff I S ∈ B) (I : σ →₀ ℕ) :
    coeff I (liftToSubfieldCoeffs B S h) = ⟨coeff I S, h I⟩ := rfl

lemma liftToSubfieldCoeffs_eq_of_map_eq (B : Subfield Q) {S : MvPowerSeries σ Q} (h : ∀ I, coeff I S ∈ B)
    {f : MvPowerSeries σ B} (hf : map B.subtype f = S) : liftToSubfieldCoeffs B S h = f := by
  subst hf
  ext I
  rw [coeff_liftToSubfieldCoeffs]
  exact MvPowerSeries.coeff_map _ _ _

lemma hasBoundedCoeffs_liftToSubfieldCoeffs (B : Subfield Q) {S : MvPowerSeries σ Q} (h : ∀ I, coeff I S ∈ B) (hS : HasBoundedCoeffs S) :
    HasBoundedCoeffs (liftToSubfieldCoeffs B S h) := by
  obtain ⟨C, hC⟩ := hS
  exact ⟨C, fun I => by rw [coeff_liftToSubfieldCoeffs]; exact hC I⟩

lemma supNorm_liftToSubfieldCoeffs (B : Subfield Q) {S : MvPowerSeries σ Q} (h : ∀ I, coeff I S ∈ B) :
    Desingularization.NonarchimedeanAnalysis.supNorm (liftToSubfieldCoeffs B S h) = Desingularization.NonarchimedeanAnalysis.supNorm S := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1

lemma map_subtype_mem_boundedSeriesSubring (B : Subfield Q) (f : {f : MvPowerSeries σ B // HasBoundedCoeffs f}) :
    map B.subtype f.1 ∈ boundedSeriesSubring B := by
  obtain ⟨C, hC⟩ := f.2
  exact ⟨⟨C, fun I => by rw [MvPowerSeries.coeff_map]; exact hC I⟩,
    fun I => by rw [MvPowerSeries.coeff_map]; exact (coeff I f.1).2⟩

theorem simpleRootsNearRange_of_boundedSeries_dense (B : Subfield Q) (N : Set Q) (ζ : {f : MvPowerSeries σ B // HasBoundedCoeffs f} → Q)
    (hadd : ∀ f g h : {f : MvPowerSeries σ B // HasBoundedCoeffs f}, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
    (hmul : ∀ f g h : {f : MvPowerSeries σ B // HasBoundedCoeffs f}, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
    (hiso : ∀ f, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1)
    (hcst : ∀ (c : B) (f : {f : MvPowerSeries σ B // HasBoundedCoeffs f}), f.1 = MvPowerSeries.C c → ζ f = c)
    (hden : ∀ x ∈ N, ∃ f g, ‖x - ζ f / ζ g‖ < 1)
    (ι la : A →+* Q) (hnorm : ∀ a, ‖la a‖ = ‖ι a‖) (hιB : ∀ a, ι a ∈ B)
    (Λ : A → {f : MvPowerSeries σ B // HasBoundedCoeffs f}) (hΛζ : ∀ a, ζ (Λ a) = la a)
    (hΛ0 : ∀ a, ((constantCoeff (Λ a).1 : B) : Q) = ι a) (hΛle : ∀ a I, ‖((coeff I (Λ a).1 : B) : Q)‖ ≤ ‖ι a‖)
    (hnorms : ∀ r : ℝ, 0 < r → r < 1 → ∃ a ∈ B, ‖a‖ = r)
    (hbig : ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (residueSubfield B.subtype) (residue u))
    (hB : SimpleRootsNearRange ι B) : SimpleRootsNearRange la N := by
  classical
  let L : (S : MvPowerSeries σ Q) → S ∈ boundedSeriesSubring B → {f : MvPowerSeries σ B // HasBoundedCoeffs f} :=
    fun S h => ⟨liftToSubfieldCoeffs B S h.2, hasBoundedCoeffs_liftToSubfieldCoeffs B h.2 h.1⟩
  have hmapL : ∀ S (h : S ∈ boundedSeriesSubring B), map B.subtype (L S h).1 = S := fun S h => by
    ext I
    rw [MvPowerSeries.coeff_map]
    rfl
  have hLmap : ∀ (f : {f : MvPowerSeries σ B // HasBoundedCoeffs f}) (h : map B.subtype f.1 ∈ boundedSeriesSubring B),
      L _ h = f := fun f h => Subtype.ext (liftToSubfieldCoeffs_eq_of_map_eq B h.2 rfl)
  let ζQ : MvPowerSeries σ Q → Q := fun S => if h : S ∈ boundedSeriesSubring B then ζ (L S h) else 0
  have hζQ : ∀ S (h : S ∈ boundedSeriesSubring B), ζQ S = ζ (L S h) := fun S h => dif_pos h
  have hζmap : ∀ f : {f : MvPowerSeries σ B // HasBoundedCoeffs f}, ζQ (map B.subtype f.1) = ζ f := fun f => by
    rw [hζQ _ (map_subtype_mem_boundedSeriesSubring B f), hLmap f (map_subtype_mem_boundedSeriesSubring B f)]
  refine simpleRootsNearRange_of_series B N ζQ ?_ ?_ ?_ ?_ ?_ ι la hnorm hιB (fun a => map B.subtype (Λ a).1)
    (fun a => map_subtype_mem_boundedSeriesSubring B (Λ a)) (fun a => by rw [hζmap, hΛζ]) ?_ ?_ hnorms hbig hB
  · intro S hS T hT
    rw [hζQ _ hS, hζQ _ hT, hζQ _ ((boundedSeriesSubring B).add_mem hS hT)]
    exact hadd (L S hS) (L T hT) _ (liftToSubfieldCoeffs_eq_of_map_eq B _ (by rw [map_add, hmapL S hS, hmapL T hT]))
  · intro S hS T hT
    rw [hζQ _ hS, hζQ _ hT, hζQ _ ((boundedSeriesSubring B).mul_mem hS hT)]
    exact hmul (L S hS) (L T hT) _ (liftToSubfieldCoeffs_eq_of_map_eq B _ (by rw [map_mul, hmapL S hS, hmapL T hT]))
  · intro c hc
    rw [hζQ _ (C_mem_boundedSeriesSubring B hc)]
    exact hcst ⟨c, hc⟩ _ (liftToSubfieldCoeffs_eq_of_map_eq B _ (by rw [MvPowerSeries.map_C]; rfl))
  · intro S hS
    rw [hζQ _ hS, hiso]
    exact supNorm_liftToSubfieldCoeffs B hS.2
  · intro x hx
    obtain ⟨f, g, hfg⟩ := hden x hx
    exact ⟨_, map_subtype_mem_boundedSeriesSubring B f, _, map_subtype_mem_boundedSeriesSubring B g, by rw [hζmap, hζmap]; exact hfg⟩
  · intro a
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    exact hΛ0 a
  · intro a I
    rw [MvPowerSeries.coeff_map]
    exact hΛle a I

end

end Desingularization.NilpotentDerivations.PrimitiveElements
