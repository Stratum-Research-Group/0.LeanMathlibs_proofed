import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PolynomialApproximation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} (hR : RestrictedSeriesData T)
include hR

noncomputable def restrictionBounded : T.KK →+* boundedSubring m P :=
  (restrictionHom hR).codRestrict (boundedSubring m P) fun x => (hR.iso x).1

noncomputable def hullMap : T.KK →+* hullAlgebra m P := (comparisonHom m P).comp (restrictionBounded hR)

lemma norm_homomorphism (x : T.KK) : ‖hullMap hR x‖ = ‖(x : P)‖ := by
  rw [hullMap, RingHom.comp_apply, norm_comparisonMap]
  exact supNorm_restrict hR x

lemma homomorphism_mem_subfield {x : T.KK} (hx : (x : P) ∈ T.K') : hullMap hR x = hullCoeff m P x := by
  rw [hullMap, RingHom.comp_apply, hullCoeff, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (hR.cst x hx)

lemma homomorphism_eq (x : T.KK) : hullMap hR x = comparisonHom m P ⟨T.restriction x, (hR.iso x).1⟩ := rfl

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma eval_presentation (f : Fin m → boundedSubring m P) (G₀ : MvPolynomial (Fin m) P) :
    MvPolynomial.eval₂ (hullCoeff m P) (fun i => comparisonHom m P (f i)) G₀ =
      comparisonHom m P ⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
        isBounded_eval₂ G₀ _ fun i => (f i).2⟩ := by
  have e : (⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
      isBounded_eval₂ G₀ _ fun i => (f i).2⟩ : boundedSubring m P) = MvPolynomial.eval₂ (constant m P) f G₀ := by
    apply Subtype.ext
    show _ = (boundedSubring m P).subtype (MvPolynomial.eval₂ (constant m P) f G₀)
    rw [MvPolynomial.eval₂_comp_left]; rfl
  rw [e, MvPolynomial.eval₂_comp_left]; rfl

lemma gaussNorm_polynomial (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (f : Fin m → boundedSubring m P)
    (hf : ∀ i, IntegralSubring (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (extensionField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (f i : MvPowerSeries (Fin m) P))
    (hind : AlgebraicIndependent (extensionField P) wb) : GaussLemma (hullPolynomial m P) (fun i => comparisonHom m P (f i)) := by
  refine ⟨fun i => by rw [norm_comparisonMap]; exact supNorm_le_one_of_isPowerBounded (hf i), fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (hullCoeff m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨G₀, rfl⟩ := hr
  rw [MvPolynomial.eval_map, eval_presentation, norm_comparisonMap, MvPolynomial.coeff_map, _root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull.norm_algebraMap]
  have hK : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ (⊤ : Subfield P), ‖x‖ = r := fun r hr => by
    obtain ⟨a, ha⟩ := hP r hr; exact ⟨a, trivial, ha⟩
  have hind1 : AlgebraicIndependent (baseField (⊤ : Subfield P)) wb :=
    hind.restrictScalars (Subtype.val_injective)
  have hind2 : AlgebraicIndependent (baseField (⊤ : Subfield P)) fun i => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (f i : MvPowerSeries (Fin m) P) := by
    have := hind1.map' (f := ((MvPolynomial.coeToMvPowerSeries.algHom (extensionField P)).restrictScalars
      (baseField (⊤ : Subfield P)) : MvPolynomial (Fin m) (extensionField P) →ₐ[baseField (⊤ : Subfield P)] MvPowerSeries (Fin m) (extensionField P)))
      (MvPolynomial.coe_injective _ _)
    convert this using 1
    funext a; rw [← hwb a]; rfl
  exact gaussNorm_eq_of_reduction_ne_zero (⊤ : Subfield P) hK (fun i => (f i : MvPowerSeries (Fin m) P)) hf hind2 G₀
    (fun _ => trivial) I

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_eval₂ {τ : Type*} (G : MvPolynomial τ P) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_C a
  | add a b ha hb => rw [MvPolynomial.eval₂_add]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_add ha hb
  | mul_X a i ha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_mul ha (hf i)

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_add (hf a) ih

noncomputable def hullBound {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (valuationSubring P)) (i : Fin s) : hullAlgebra m P :=
  comparisonHom m P ⟨((MvPolynomial.map (valuationSubring P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
    isBounded_coe _⟩

lemma exists_norm_margin (f : Fin m → boundedSubring m P) (hf : ∀ i, IntegralSubring (f i : MvPowerSeries (Fin m) P))
    (hfr : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (extensionField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (f i : MvPowerSeries (Fin m) P))
    {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (valuationSubring P))
    (hspan : Submodule.span (Algebra.adjoin (extensionField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (bt' i)) = ⊤)
    (Z : MvPolynomial (Fin m) (valuationSubring P)) :
    ∃ l, IsInSupport (hullPolynomial m P) (fun i => comparisonHom m P (f i)) (hullBound bt') l ∧
      ‖comparisonHom m P ⟨((MvPolynomial.map (valuationSubring P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
        isBounded_coe _⟩ - l‖ < 1 := by
  classical
  set bt := fun i => MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (bt' i) with hbt
  have hZ : MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) Z ∈ Submodule.span
      (Algebra.adjoin (extensionField P) (Set.range wb)) (Set.range bt) := by rw [hspan]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (extensionField P), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (extensionField P))) ∈ (MvPolynomial.aeval (R := extensionField P) wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ' using fun i => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (Q i)
  have hfi : ∀ i, IntegralSubring ((fun a => (f a : MvPowerSeries (Fin m) P)) i) := hf
  set Gs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (valuationSubring P).subtype)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (Q' i) with hGs
  have hGsI : ∀ i, IntegralSubring (Gs i) := fun i => isPowerBounded_eval₂ _ _ hfi
  have hGsB : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (Gs i) := fun i => ⟨1, hGsI i⟩
  have hGs2 : ∀ i, Gs i = MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (MvPolynomial.map (valuationSubring P).subtype (Q' i)) := fun i => by
    rw [hGs, MvPolynomial.eval₂_map]
  set g : Fin s → hullAlgebra m P := fun i => comparisonHom m P ⟨Gs i, hGsB i⟩ with hg
  have hgPW : ∀ i, g i ∈ powerSeries (hullPolynomial m P) (fun i => comparisonHom m P (f i)) := by
    intro i
    obtain ⟨A', hA'⟩ := eval₂_algebraMap_mem_subalgebra (MvPolynomial.map (valuationSubring P).subtype (Q' i)) (fun i => comparisonHom m P (f i))
    refine ⟨A', ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, hA', eval_presentation]
    exact congrArg (comparisonHom m P) (Subtype.ext (hGs2 i).symm)
  refine ⟨∑ i, g i * hullBound bt' i, ⟨g, fun i => ⟨hgPW i, ?_⟩, rfl⟩, ?_⟩
  · rw [hg, norm_comparisonMap]; exact supNorm_le_one_of_isPowerBounded (hGsI i)
  set Bs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    ((MvPolynomial.map (valuationSubring P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hBs
  set Zs : MvPowerSeries (Fin m) P :=
    ((MvPolynomial.map (valuationSubring P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hZs
  have hcoeI : ∀ Y : MvPolynomial (Fin m) (valuationSubring P), IntegralSubring (((MvPolynomial.map (valuationSubring P).subtype Y :
      MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P)) := fun Y I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact norm_le_of_mem_integers _
  set D := Zs - ∑ i, Gs i * Bs i with hD
  have hDB : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded D := SeriesComposition.hasBoundedCoeffs_sub (isBounded_coe _) (SeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ =>
    SeriesComposition.hasBoundedCoeffs_mul (hGsB i) (isBounded_coe _))
  have hΦD : comparisonHom m P ⟨Zs, isBounded_coe _⟩ - ∑ i, g i * hullBound bt' i = comparisonHom m P ⟨D, hDB⟩ := by
    have e : (⟨D, hDB⟩ : boundedSubring m P) = ⟨Zs, isBounded_coe _⟩ - ∑ i, (⟨Gs i, hGsB i⟩ : boundedSubring m P) *
        ⟨Bs i, isBounded_coe _⟩ := by
      apply Subtype.ext; simp [hD]
    rw [e, RingHom.map_sub, RingHom.map_finsetSum]
    simp only [map_mul]
    rfl
  rw [hΦD, norm_comparisonMap]
  show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm D < 1
  have hprodI : ∀ i, IntegralSubring (Gs i * Bs i) := fun i => isInteger_mul (hGsI i) (hcoeI _)
  have hsumI := reduction_sum Finset.univ (fun i => Gs i * Bs i) hprodI
  have hDI : IntegralSubring D := isInteger_sub (hcoeI Z) hsumI.2
  have hDr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted D := Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_sub (Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_coe _)
    (isRestricted_sum _ _ fun i => Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_mul (by rw [hGs2]; exact isRestricted_eval₂ _ _ hfr)
      (Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_coe _))
  refine supNorm_lt_one_of_reduction_eq_zero hDr hDI ?_
  rw [hD, reduction_sub (hcoeI Z) hsumI.2, hsumI.1, sub_eq_zero, reduction_coe_map]
  have hterm : ∀ i, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (Gs i * Bs i) =
      ((MvPolynomial.aeval wb (Q i) * bt i : MvPolynomial (Fin m) (extensionField P)) : MvPowerSeries (Fin m) (extensionField P)) := by
    intro i
    rw [reduction_mul (hGsI i) (hcoeI _), hGs, reduction_eval₂_coe (Q' i) _ hfi wb hwb, hQ' i, reduction_coe_map,
      MvPolynomial.coe_mul]
  simp_rw [hterm]
  rw [← hr]
  have : ∑ i, (r i) • bt i = ∑ i, MvPolynomial.aeval wb (Q i) * bt i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := extensionField P)) _ _

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
