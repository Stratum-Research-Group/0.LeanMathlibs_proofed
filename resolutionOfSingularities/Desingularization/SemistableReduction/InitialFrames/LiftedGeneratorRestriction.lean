import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.InitialFrames.NoetherNormalization
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.SemistableReduction.AffinoidFrames.TateClosure Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)
include hR

noncomputable def restrictionBounded : T.KK →+* Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P :=
  (restrictionRingHom hR).codRestrict (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) fun x => (hR.iso x).1

noncomputable def restrictionCompletion : T.KK →+* completedField m P := (boundedToCompletion m P).comp (restrictionBounded hR)

lemma norm_restrictionCompletion (x : T.KK) : ‖restrictionCompletion hR x‖ = ‖(x : P)‖ := by
  rw [restrictionCompletion, RingHom.comp_apply, norm_boundedToCompletion]; exact supNorm_restriction_eq_norm hR x

lemma restrictionCompletion_eq_completedConst_of_mem {x : T.KK} (hx : (x : P) ∈ T.K') : restrictionCompletion hR x = completedConst m P x := by
  rw [restrictionCompletion, RingHom.comp_apply, completedConst, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (hR.cst x hx)

lemma restrictionCompletion_eq_boundedToCompletion (x : T.KK) : restrictionCompletion hR x = boundedToCompletion m P ⟨T.restriction x, (hR.iso x).1⟩ := rfl

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma eval₂_boundedToCompletion (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (G₀ : MvPolynomial (Fin m) P) :
    MvPolynomial.eval₂ (completedConst m P) (fun i => boundedToCompletion m P (f i)) G₀ =
      boundedToCompletion m P ⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
        isBounded_eval₂ G₀ _ fun i => (f i).2⟩ := by
  have e : (⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
      isBounded_eval₂ G₀ _ fun i => (f i).2⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = MvPolynomial.eval₂ (boundedConst m P) f G₀ := by
    apply Subtype.ext
    show _ = (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P).subtype (MvPolynomial.eval₂ (boundedConst m P) f G₀)
    rw [MvPolynomial.eval₂_comp_left]; rfl
  rw [e, MvPolynomial.eval₂_comp_left]; rfl

lemma isGaussVariables_constantSubfield_of_algebraicIndependent (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P))
    (hind : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb) : IsGaussVariables (constantSubfield m P) (fun i => boundedToCompletion m P (f i)) := by
  refine ⟨fun i => by rw [norm_boundedToCompletion]; exact supNorm_le_one_of_isIntegralSeries (hf i), fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (completedConst m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨G₀, rfl⟩ := hr
  rw [MvPolynomial.eval_map, eval₂_boundedToCompletion, norm_boundedToCompletion, MvPolynomial.coeff_map, norm_completedConst]
  have hK : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ (⊤ : Subfield P), ‖x‖ = r := fun r hr => by
    obtain ⟨a, ha⟩ := hP r hr; exact ⟨a, trivial, ha⟩
  have hind1 : AlgebraicIndependent (residueSubfield (⊤ : Subfield P)) wb :=
    hind.restrictScalars (Subtype.val_injective)
  have hind2 : AlgebraicIndependent (residueSubfield (⊤ : Subfield P)) fun i => Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P) := by
    have := hind1.map' (f := ((MvPolynomial.coeToMvPowerSeries.algHom (Desingularization.NilpotentDerivations.Reduction.residueField P)).restrictScalars
      (residueSubfield (⊤ : Subfield P)) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) →ₐ[residueSubfield (⊤ : Subfield P)] MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
      (MvPolynomial.coe_injective _ _)
    convert this using 1
    funext a; rw [← hwb a]; rfl
  exact norm_coeff_le_supNorm_eval₂_of_indep_reduction (⊤ : Subfield P) hK (fun i => (f i : MvPowerSeries (Fin m) P)) hf hind2 G₀
    (fun _ => trivial) I

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_eval₂ {τ : Type*} (G : MvPolynomial τ P) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_C a
  | add a b ha hb => rw [MvPolynomial.eval₂_add]; exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_add ha hb
  | mul_X a i ha => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_mul ha (hf i)

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_add (hf a) ih

noncomputable def liftedGenerator {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (i : Fin s) : completedField m P :=
  boundedToCompletion m P ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
    isBounded_coe _⟩

lemma exists_isIntegralPolyCombination_norm_sub_lt_one (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P))
    (hfr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P))
    {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P))
    (hspan : Submodule.span (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = ⊤)
    (Z : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
    ∃ l, IsIntegralPolyCombination (constantSubfield m P) (fun i => boundedToCompletion m P (f i)) (liftedGenerator bt') l ∧
      ‖boundedToCompletion m P ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
        isBounded_coe _⟩ - l‖ < 1 := by
  classical
  set bt := fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i) with hbt
  have hZ : MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) Z ∈ Submodule.span
      (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb)) (Set.range bt) := by rw [hspan]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) ∈ (MvPolynomial.aeval (R := Desingularization.NilpotentDerivations.Reduction.residueField P) wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ' using fun i => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (Q i)
  have hfi : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs ((fun a => (f a : MvPowerSeries (Fin m) P)) i) := hf
  set Gs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (Q' i) with hGs
  have hGsI : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (Gs i) := fun i => isIntegralSeries_eval₂ _ _ hfi
  have hGsB : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Gs i) := fun i => ⟨1, hGsI i⟩
  have hGs2 : ∀ i, Gs i = MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i)) := fun i => by
    rw [hGs, MvPolynomial.eval₂_map]
  set g : Fin s → completedField m P := fun i => boundedToCompletion m P ⟨Gs i, hGsB i⟩ with hg
  have hgPW : ∀ i, g i ∈ polynomialValues (constantSubfield m P) (fun i => boundedToCompletion m P (f i)) := by
    intro i
    obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i)) (fun i => boundedToCompletion m P (f i))
    refine ⟨A', ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, hA', eval₂_boundedToCompletion]
    exact congrArg (boundedToCompletion m P) (Subtype.ext (hGs2 i).symm)
  refine ⟨∑ i, g i * liftedGenerator bt' i, ⟨g, fun i => ⟨hgPW i, ?_⟩, rfl⟩, ?_⟩
  · rw [hg, norm_boundedToCompletion]; exact supNorm_le_one_of_isIntegralSeries (hGsI i)
  set Bs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hBs
  set Zs : MvPowerSeries (Fin m) P :=
    ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hZs
  have hcoeI : ∀ Y : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P), Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Y :
      MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P)) := fun Y I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  set D := Zs - ∑ i, Gs i * Bs i with hD
  have hDB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs D := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (isBounded_coe _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hGsB i) (isBounded_coe _))
  have hΦD : boundedToCompletion m P ⟨Zs, isBounded_coe _⟩ - ∑ i, g i * liftedGenerator bt' i = boundedToCompletion m P ⟨D, hDB⟩ := by
    have e : (⟨D, hDB⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = ⟨Zs, isBounded_coe _⟩ - ∑ i, (⟨Gs i, hGsB i⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) *
        ⟨Bs i, isBounded_coe _⟩ := by
      apply Subtype.ext; simp [hD]
    rw [e, RingHom.map_sub, RingHom.map_finsetSum]
    simp only [map_mul]
    rfl
  rw [hΦD, norm_boundedToCompletion]
  show Desingularization.NonarchimedeanAnalysis.supNorm D < 1
  have hprodI : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (Gs i * Bs i) := fun i => Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_mul (hGsI i) (hcoeI _)
  have hsumI := reduction_sum_of_integral Finset.univ (fun i => Gs i * Bs i) hprodI
  have hDI : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs D := Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_sub (hcoeI Z) hsumI.2
  have hDr : Desingularization.NonarchimedeanAnalysis.IsRestricted D := Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_sub (Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe _)
    (isRestricted_sum _ _ fun i => Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_mul (by rw [hGs2]; exact isRestricted_eval₂ _ _ hfr)
      (Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe _))
  refine supNorm_lt_one_of_reduction_eq_zero hDr hDI ?_
  rw [hD, Desingularization.NilpotentDerivations.Reduction.reduction_sub (hcoeI Z) hsumI.2, hsumI.1, sub_eq_zero, reduction_coe_map_subtype]
  have hterm : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (Gs i * Bs i) =
      ((MvPolynomial.aeval wb (Q i) * bt i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [Desingularization.NilpotentDerivations.Reduction.reduction_mul (hGsI i) (hcoeI _), hGs, reduction_eval₂_integral (Q' i) _ hfi wb hwb, hQ' i, reduction_coe_map_subtype,
      MvPolynomial.coe_mul]
  simp_rw [hterm]
  rw [← hr]
  have : ∑ i, (r i) • bt i = ∑ i, MvPolynomial.aeval wb (Q i) * bt i := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
