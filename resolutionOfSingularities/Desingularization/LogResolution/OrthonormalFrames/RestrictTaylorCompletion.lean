import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.OrthonormalFrames.AlgebraicIndependentSpanOfReduction
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} (hR : RestrictTaylorProperties T)
include hR

noncomputable def restrictTaylorBounded : T.KK →+* Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P :=
  (restrictTaylorHom hR).codRestrict (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) fun x => (hR.iso x).1

noncomputable def restrictTaylorCompletion : T.KK →+* completedSeriesField m P := (boundedSeriesToCompletion m P).comp (restrictTaylorBounded hR)

lemma norm_restrictTaylorCompletion (x : T.KK) : ‖restrictTaylorCompletion hR x‖ = ‖(x : P)‖ := by
  rw [restrictTaylorCompletion, RingHom.comp_apply, norm_boundedSeriesToCompletion]; exact supNorm_restrictTaylor hR x

lemma restrictTaylorCompletion_of_mem_coeffField {x : T.KK} (hx : (x : P) ∈ T.K') : restrictTaylorCompletion hR x = completionC m P x := by
  rw [restrictTaylorCompletion, RingHom.comp_apply, completionC, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (hR.cst x hx)

lemma restrictTaylorCompletion_eq (x : T.KK) : restrictTaylorCompletion hR x = boundedSeriesToCompletion m P ⟨T.restrictTaylor x, (hR.iso x).1⟩ := rfl

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma eval₂_boundedSeriesToCompletion (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (G₀ : MvPolynomial (Fin m) P) :
    MvPolynomial.eval₂ (completionC m P) (fun i => boundedSeriesToCompletion m P (f i)) G₀ =
      boundedSeriesToCompletion m P ⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
        hasBoundedCoeffs_eval₂ G₀ _ fun i => (f i).2⟩ := by
  have e : (⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
      hasBoundedCoeffs_eval₂ G₀ _ fun i => (f i).2⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = MvPolynomial.eval₂ (boundedC m P) f G₀ := by
    apply Subtype.ext
    show _ = (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P).subtype (MvPolynomial.eval₂ (boundedC m P) f G₀)
    rw [MvPolynomial.eval₂_comp_left]; rfl
  rw [e, MvPolynomial.eval₂_comp_left]; rfl

lemma isGaussVariables_boundedSeriesToCompletion_of_reduction (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P))
    (hind : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb) : IsGaussVariables (constantSubfield m P) (fun i => boundedSeriesToCompletion m P (f i)) := by
  refine ⟨fun i => by rw [norm_boundedSeriesToCompletion]; exact supNorm_le_one_of_hasIntegralCoeffs (hf i), fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (completionC m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨G₀, rfl⟩ := hr
  rw [MvPolynomial.eval_map, eval₂_boundedSeriesToCompletion, norm_boundedSeriesToCompletion, MvPolynomial.coeff_map, norm_completionC]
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
  exact norm_coeff_le_supNorm_eval₂_of_reduction_indep (⊤ : Subfield P) hK (fun i => (f i : MvPowerSeries (Fin m) P)) hf hind2 G₀
    (fun _ => trivial) I

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_eval₂ {τ : Type*} (G : MvPolynomial τ P) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_C a
  | add a b ha hb => rw [MvPolynomial.eval₂_add]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_add ha hb
  | mul_X a i ha => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_mul ha (hf i)

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_add (hf a) ih

noncomputable def liftedGeneratorCompletion {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (i : Fin s) : completedSeriesField m P :=
  boundedSeriesToCompletion m P ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
    hasBoundedCoeffs_coe _⟩

lemma exists_isBoundedPolynomialCombination_norm_sub_lt_one (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P))
    (hfr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P))
    {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P))
    (hspan : Submodule.span (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = ⊤)
    (Z : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
    ∃ l, IsBoundedPolynomialCombination (constantSubfield m P) (fun i => boundedSeriesToCompletion m P (f i)) (liftedGeneratorCompletion bt') l ∧
      ‖boundedSeriesToCompletion m P ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
        hasBoundedCoeffs_coe _⟩ - l‖ < 1 := by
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
  have hGsI : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (Gs i) := fun i => hasIntegralCoeffs_eval₂ _ _ hfi
  have hGsB : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Gs i) := fun i => ⟨1, hGsI i⟩
  have hGs2 : ∀ i, Gs i = MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i)) := fun i => by
    rw [hGs, MvPolynomial.eval₂_map]
  set g : Fin s → completedSeriesField m P := fun i => boundedSeriesToCompletion m P ⟨Gs i, hGsB i⟩ with hg
  have hgPW : ∀ i, g i ∈ polynomialValues (constantSubfield m P) (fun i => boundedSeriesToCompletion m P (f i)) := by
    intro i
    obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq_eval₂_completionC (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i)) (fun i => boundedSeriesToCompletion m P (f i))
    refine ⟨A', ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, hA', eval₂_boundedSeriesToCompletion]
    exact congrArg (boundedSeriesToCompletion m P) (Subtype.ext (hGs2 i).symm)
  refine ⟨∑ i, g i * liftedGeneratorCompletion bt' i, ⟨g, fun i => ⟨hgPW i, ?_⟩, rfl⟩, ?_⟩
  · rw [hg, norm_boundedSeriesToCompletion]; exact supNorm_le_one_of_hasIntegralCoeffs (hGsI i)
  set Bs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hBs
  set Zs : MvPowerSeries (Fin m) P :=
    ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hZs
  have hcoeI : ∀ Y : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P), Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Y :
      MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P)) := fun Y I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  set D := Zs - ∑ i, Gs i * Bs i with hD
  have hDB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs D := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_coe _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hGsB i) (hasBoundedCoeffs_coe _))
  have hΦD : boundedSeriesToCompletion m P ⟨Zs, hasBoundedCoeffs_coe _⟩ - ∑ i, g i * liftedGeneratorCompletion bt' i = boundedSeriesToCompletion m P ⟨D, hDB⟩ := by
    have e : (⟨D, hDB⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = ⟨Zs, hasBoundedCoeffs_coe _⟩ - ∑ i, (⟨Gs i, hGsB i⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) *
        ⟨Bs i, hasBoundedCoeffs_coe _⟩ := by
      apply Subtype.ext; simp [hD]
    rw [e, (boundedSeriesToCompletion m P).map_sub, (boundedSeriesToCompletion m P).map_finsetSum]
    simp only [map_mul]
    rfl
  rw [hΦD, norm_boundedSeriesToCompletion]
  show Desingularization.NonarchimedeanAnalysis.supNorm D < 1
  have hprodI : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (Gs i * Bs i) := fun i => Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_mul (hGsI i) (hcoeI _)
  have hsumI := reduction_sum_and_hasIntegralCoeffs_sum Finset.univ (fun i => Gs i * Bs i) hprodI
  have hDI : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs D := Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_sub (hcoeI Z) hsumI.2
  have hDr : Desingularization.NonarchimedeanAnalysis.IsRestricted D := Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_sub (Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_coe _)
    (isRestricted_sum _ _ fun i => Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_mul (by rw [hGs2]; exact isRestricted_eval₂ _ _ hfr)
      (Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_coe _))
  refine supNorm_lt_one_of_reduction_eq_zero hDr hDI ?_
  rw [hD, Desingularization.NilpotentDerivations.Reduction.reduction_sub (hcoeI Z) hsumI.2, hsumI.1, sub_eq_zero, reduction_coe_map_subtype]
  have hterm : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (Gs i * Bs i) =
      ((MvPolynomial.aeval wb (Q i) * bt i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [Desingularization.NilpotentDerivations.Reduction.reduction_mul (hGsI i) (hcoeI _), hGs, reduction_eval₂_subtype_eq_aeval (Q' i) _ hfi wb hwb, hQ' i, reduction_coe_map_subtype,
      MvPolynomial.coe_mul]
  simp_rw [hterm]
  rw [← hr]
  have : ∑ i, (r i) • bt i = ∑ i, MvPolynomial.aeval wb (Q i) * bt i := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
