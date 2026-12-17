import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateDecomposition
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem norm_coeff_inv_le [Finite σ] (g : MvPowerSeries σ P) (h0 : constantCoeff g ≠ 0)
    (hg : ∀ I, ‖coeff I g‖ ≤ ‖constantCoeff g‖) : ∀ I, ‖coeff I g⁻¹‖ ≤ ‖constantCoeff g‖⁻¹ := by
  classical
  intro I
  induction I using WellFoundedLT.induction with
  | _ I ih =>
  rw [coeff_inv]
  split_ifs with hI
  · rw [norm_inv]
  · rw [norm_mul, norm_neg, norm_inv]
    have hsum : ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal I,
        if x.2 < I then coeff x.1 g * coeff x.2 g⁻¹ else 0‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
      split_ifs with hx
      · rw [norm_mul]
        calc _ ≤ ‖constantCoeff g‖ * ‖constantCoeff g‖⁻¹ :=
              mul_le_mul (hg _) (ih _ hx) (norm_nonneg _) (norm_nonneg _)
          _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)
      · simp
    calc _ ≤ ‖constantCoeff g‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (norm_nonneg _))
      _ = _ := mul_one _
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n : ℕ}

def lift (M : IntermediateField k K) (Φ : M →ₐ[k] series n P) (C : Fin n → series n P) (x : K) : Prop :=
  ∃ hx : x ∈ M, ∃ g : series n P, IsBounded g ∧ Φ ⟨x, hx⟩ = subst C g

variable {M : IntermediateField k K} {Φ : M →ₐ[k] series n P} {C : Fin n → series n P}

theorem hasSubst_of_coeffwiseInjective (hC : ComparisonInjective C) : HasSubst C :=
  hasSubst_of_constantCoeff_zero fun m => (hC.1 m).2

theorem injective_of_coeffwiseInjective (hC : ComparisonInjective C) {g g' : series n P} (hg : IsBounded g) (hg' : IsBounded g')
    (h : subst C g = subst C g') : g = g' := by
  have hs := hasSubst_of_coeffwiseInjective hC
  rw [← sub_eq_zero]
  ext I
  obtain ⟨I', hI'⟩ := hC.2 (g - g') (hasBoundedCoeffs_sub hg hg') I
  rw [subst_sub hs, h, sub_self, map_zero, norm_zero] at hI'
  simpa using norm_le_zero_iff.1 hI'

theorem lift_add (hC : ComparisonInjective C) {x y : K} (hx : lift M Φ C x) (hy : lift M Φ C y) :
    lift M Φ C (x + y) := by
  obtain ⟨hx, g, hg, e⟩ := hx; obtain ⟨hy, g', hg', e'⟩ := hy
  refine ⟨M.add_mem hx hy, g + g', hasBoundedCoeffs_add hg hg', ?_⟩
  rw [subst_add (hasSubst_of_coeffwiseInjective hC), ← e, ← e', ← map_add]; rfl

theorem lift_mul (hC : ComparisonInjective C) {x y : K} (hx : lift M Φ C x) (hy : lift M Φ C y) :
    lift M Φ C (x * y) := by
  obtain ⟨hx, g, hg, e⟩ := hx; obtain ⟨hy, g', hg', e'⟩ := hy
  refine ⟨M.mul_mem hx hy, g * g', hasBoundedCoeffs_mul hg hg', ?_⟩
  rw [subst_mul (hasSubst_of_coeffwiseInjective hC), ← e, ← e', ← map_mul]; rfl

theorem lift_algebraMap (hC : ComparisonInjective C) (c : k) : lift M Φ C (algebraMap k K c) := by
  refine ⟨M.algebraMap_mem c, MvPowerSeries.C (algebraMap k P c), hasBoundedCoeffs_C _, ?_⟩
  rw [subst_C]
  have : (⟨algebraMap k K c, M.algebraMap_mem c⟩ : M) = algebraMap k M c := rfl
  rw [this, Φ.commutes, MvPowerSeries.algebraMap_apply]

theorem lift_inv (hC : ComparisonInjective C) (η : K →ₐ[k] P)
    (hconst : ∀ h : M, constantCoeff (Φ h) = η h) (hcontr : ∀ (h : M) I, ‖coeff I (Φ h)‖ ≤ ‖η h‖)
    {x : K} (hx : lift M Φ C x) : lift M Φ C x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; rw [_root_.inv_zero]; simpa using lift_algebraMap (M := M) (Φ := Φ) hC 0
  obtain ⟨hxM, g, hg, e⟩ := hx
  have hs := hasSubst_of_coeffwiseInjective hC
  have hg0 : constantCoeff g = η x := by
    rw [← constantCoeff_subst_zero (fun m => (hC.1 m).2) g, ← e, hconst]
  have hηx : η x ≠ 0 := by
    intro h; apply hx0; exact (injective_iff_map_eq_zero η).1 η.toRingHom.injective x h
  have hb : ∀ I, ‖coeff I g‖ ≤ ‖constantCoeff g‖ := by
    intro I
    obtain ⟨I', hI'⟩ := hC.2 g hg I
    rw [← e] at hI'
    rw [hg0]; exact hI'.trans (hcontr _ I')
  have hinvB := norm_coeff_inv_le g (hg0 ▸ hηx) hb
  refine ⟨M.inv_mem hxM, g⁻¹, ⟨_, hinvB⟩, ?_⟩
  have h1 : subst C g * subst C g⁻¹ = 1 := by
    rw [← subst_mul hs, MvPowerSeries.mul_inv_cancel g (hg0 ▸ hηx)]
    rw [show (1 : series n P) = MvPowerSeries.C 1 from (map_one _).symm, subst_C, map_one]
  have h2 : Φ ⟨x⁻¹, M.inv_mem hxM⟩ * Φ ⟨x, hxM⟩ = 1 := by
    rw [← map_mul]
    have : (⟨x⁻¹, M.inv_mem hxM⟩ * ⟨x, hxM⟩ : M) = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [this, map_one]
  calc Φ ⟨x⁻¹, M.inv_mem hxM⟩ = Φ ⟨x⁻¹, M.inv_mem hxM⟩ * (subst C g * subst C g⁻¹) := by
        rw [h1, mul_one]
    _ = subst C g⁻¹ := by rw [← mul_assoc, ← e, h2, one_mul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n : ℕ} {M : IntermediateField k K} {Φ : M →ₐ[k] series n P} {C : Fin n → series n P}

def liftField (hC : ComparisonInjective C) (η : K →ₐ[k] P) (hconst : ∀ h : M, constantCoeff (Φ h) = η h)
    (hcontr : ∀ (h : M) I, ‖coeff I (Φ h)‖ ≤ ‖η h‖) : IntermediateField k K where
  carrier := {x | lift M Φ C x}
  mul_mem' := fun hx hy => lift_mul hC hx hy
  one_mem' := by simpa using lift_algebraMap (M := M) (Φ := Φ) hC 1
  add_mem' := fun hx hy => lift_add hC hx hy
  zero_mem' := by simpa using lift_algebraMap (M := M) (Φ := Φ) hC 0
  algebraMap_mem' := fun c => lift_algebraMap hC c
  inv_mem' := fun _ hx => lift_inv hC η hconst hcontr hx

variable (M' : IntermediateField k K) (hlift : ∀ x : M', lift M Φ C x)

noncomputable def comparisonMap (x : M') : series n P := Classical.choose (hlift x).2

theorem hasBoundedCoeffs_univariateSubstMap (x : M') : IsBounded (comparisonMap M' hlift x) := (Classical.choose_spec (hlift x).2).1

theorem univariateSubstMap_spec (x : M') (hx : (x : K) ∈ M) : Φ ⟨x, hx⟩ = subst C (comparisonMap M' hlift x) :=
  (Classical.choose_spec (hlift x).2).2

theorem univariateSubstMap_unique (hC : ComparisonInjective C) (x : M') {g : series n P} (hg : IsBounded g) (hx : (x : K) ∈ M)
    (h : Φ ⟨x, hx⟩ = subst C g) : comparisonMap M' hlift x = g :=
  injective_of_coeffwiseInjective hC (hasBoundedCoeffs_univariateSubstMap M' hlift x) hg (by rw [← univariateSubstMap_spec M' hlift x hx, h])

noncomputable def IsComparisonMap (hC : ComparisonInjective C) : M' →ₐ[k] series n P where
  toFun := comparisonMap M' hlift
  map_one' := by
    refine univariateSubstMap_unique M' hlift hC 1 hasBoundedCoeffs_one (hlift 1).1 ?_
    rw [show (1 : series n P) = MvPowerSeries.C 1 from (map_one _).symm, subst_C, map_one]
    exact map_one Φ
  map_mul' := fun x y => by
    refine univariateSubstMap_unique M' hlift hC (x * y) (hasBoundedCoeffs_mul (hasBoundedCoeffs_univariateSubstMap M' hlift x) (hasBoundedCoeffs_univariateSubstMap M' hlift y))
      (hlift (x * y)).1 ?_
    rw [subst_mul (hasSubst_of_coeffwiseInjective hC), ← univariateSubstMap_spec M' hlift x (hlift x).1,
      ← univariateSubstMap_spec M' hlift y (hlift y).1, ← map_mul]; rfl
  map_zero' := by
    refine univariateSubstMap_unique M' hlift hC 0 hasBoundedCoeffs_zero (hlift 0).1 ?_
    rw [show (0 : series n P) = MvPowerSeries.C 0 from (map_zero _).symm, subst_C, map_zero]
    exact map_zero Φ
  map_add' := fun x y => by
    refine univariateSubstMap_unique M' hlift hC (x + y) (hasBoundedCoeffs_add (hasBoundedCoeffs_univariateSubstMap M' hlift x) (hasBoundedCoeffs_univariateSubstMap M' hlift y))
      (hlift (x + y)).1 ?_
    rw [subst_add (hasSubst_of_coeffwiseInjective hC), ← univariateSubstMap_spec M' hlift x (hlift x).1,
      ← univariateSubstMap_spec M' hlift y (hlift y).1, ← map_add]; rfl
  commutes' := fun c => by
    show comparisonMap M' hlift (algebraMap k M' c) = algebraMap k (series n P) c
    rw [MvPowerSeries.algebraMap_apply]
    refine univariateSubstMap_unique M' hlift hC _ (hasBoundedCoeffs_C _) (hlift _).1 ?_
    rw [subst_C]
    have : (⟨((algebraMap k M' c : M') : K), (hlift (algebraMap k M' c)).1⟩ : M) = algebraMap k M c := rfl
    rw [this, Φ.commutes, MvPowerSeries.algebraMap_apply]

theorem substMap_apply (hC : ComparisonInjective C) (x : M') : IsComparisonMap M' hlift hC x = comparisonMap M' hlift x := rfl

theorem substMap_spec (hC : ComparisonInjective C) (x : M') (hx : (x : K) ∈ M) :
    Φ ⟨x, hx⟩ = subst C (IsComparisonMap M' hlift hC x) := univariateSubstMap_spec M' hlift x hx

theorem substMap_unique (hC : ComparisonInjective C) (x : M') {g : series n P} (hg : IsBounded g) (hx : (x : K) ∈ M)
    (h : Φ ⟨x, hx⟩ = subst C g) : IsComparisonMap M' hlift hC x = g := univariateSubstMap_unique M' hlift hC x hg hx h

theorem hasBoundedCoeffs_substMap (hC : ComparisonInjective C) (x : M') : IsBounded (IsComparisonMap M' hlift hC x) := hasBoundedCoeffs_univariateSubstMap M' hlift x

theorem constantCoeff_substMap (hC : ComparisonInjective C) (η : K →ₐ[k] P) (hconst : ∀ h : M, constantCoeff (Φ h) = η h)
    (hcontr : ∀ (h : M) I, ‖coeff I (Φ h)‖ ≤ ‖η h‖) (x : M') :
    constantCoeff (IsComparisonMap M' hlift hC x) = η x ∧ ∀ I, ‖coeff I (IsComparisonMap M' hlift hC x)‖ ≤ ‖η x‖ := by
  have hs := substMap_spec M' hlift hC x (hlift x).1
  refine ⟨?_, fun I => ?_⟩
  · rw [← constantCoeff_subst_zero (fun m => (hC.1 m).2), ← hs, hconst]
  · obtain ⟨I', hI'⟩ := hC.2 _ (hasBoundedCoeffs_substMap M' hlift hC x) I
    rw [← hs] at hI'
    exact hI'.trans (hcontr _ I')
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
