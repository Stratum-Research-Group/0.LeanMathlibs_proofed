import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RestrictedSeries
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_lift_of_mem_integers {τ : Type*} (G : MvPolynomial τ P) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G' : MvPolynomial τ (valuationSubring P), MvPolynomial.map (valuationSubring P).subtype G' = G := by
  obtain ⟨G', -, h, -⟩ := exists_bounding_polynomial (⊤ : Subfield P) G fun I => ⟨trivial, hG I⟩
  exact ⟨G', h⟩

lemma reduction_coe_map (G' : MvPolynomial (Fin m) (valuationSubring P)) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction ((MvPolynomial.map (valuationSubring P).subtype G' : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) =
      ((MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) G' : MvPolynomial (Fin m) (extensionField P)) :
        MvPowerSeries (Fin m) (extensionField P)) := by
  have e : ((MvPolynomial.map (valuationSubring P).subtype G' : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) =
      MvPowerSeries.map (valuationSubring P).subtype (G' : MvPowerSeries (Fin m) (valuationSubring P)) := by
    ext I; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  rw [e, reduction_map]
  ext I; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

lemma reduction_zero : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (0 : MvPowerSeries (Fin m) P) = 0 :=
  (reduction_eq_zero_iff (fun I => by simp)).2 fun I => by simp

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, IntegralSubring (f i)) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (f i) ∧ IntegralSubring (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using reduction_zero, fun I => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by rw [reduction_add (hf a) ih.2, ih.1], isIntegral_add (hf a) ih.2⟩

lemma reduction_eval₂_coe {τ : Type*} (c' : MvPolynomial τ (valuationSubring P)) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, IntegralSubring (f i)) (F : τ → MvPolynomial (Fin m) (extensionField P))
    (hF : ∀ i, (F i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (f i)) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (valuationSubring P).subtype) f c') =
      ((MvPolynomial.aeval F (MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) c') :
        MvPolynomial (Fin m) (extensionField P)) : MvPowerSeries (Fin m) (extensionField P)) := by
  rw [reduction_eval₂ c' f hf]
  simp_rw [← hF]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}

def coordinateValue (η : K →ₐ[k] P) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (a : Fin M) : P :=
  ∑ l, A a l * η (h l)

lemma variable_mem_field (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) : coordinateValue η h A a ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hWeightFrame.mem a l)) (T.L_le (h l))

def coordinateInField (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) : T.KK := ⟨coordinateValue η h A a, variable_mem_field hWeightFrame a⟩

lemma variable_mem_unitBall (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) : coordinateValue η h A a ∈ baseSet T.toReductionSetting :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (generator_mem_integralSubring (hWeightFrame.mem a l)) (root_mem_integralSubring (h l))

lemma variable_mem_affinoidAlgebra (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) : coordinateValue η h A a ∈ T.toReductionSetting.ambientAlgebra :=
  mem_affinoidSubalgebra_of_mem_integralSubring (variable_mem_unitBall hWeightFrame a)

lemma norm_variable (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) : ‖coordinateValue η h A a‖ ≤ 1 := hWeightFrame.le a

variable (hR : RestrictedSeriesData T) (hWeightFrame : IsWeightFrame T.toReductionSetting h A)
include hR hWeightFrame

lemma restrict_variable (a : Fin M) : T.restriction (coordinateInField hWeightFrame a) = T.coordinate h A a := by
  rw [← restrictHom_apply hR]
  have : coordinateInField hWeightFrame a = ∑ l, (⟨A a l, T.le₂ (hWeightFrame.mem a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [coordinateInField, coordinateValue]
  rw [this, map_sum, LiftedReductionData.coordinate]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictHom_apply hR, restrictHom_apply hR, hR.cst _ (hWeightFrame.mem a l), restrict_root hR, smul_eq_C_mul]

noncomputable def coordinateReduction (a : Fin M) : MvPolynomial (Fin m) (extensionField P) :=
  Classical.choose (reduction_polynomial_restrict hR (variable_mem_affinoidAlgebra hWeightFrame a) (norm_variable hWeightFrame a) (x := coordinateInField hWeightFrame a))

lemma reduction_variable_eq (a : Fin M) :
    (coordinateReduction hR hWeightFrame a : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (coordinateInField hWeightFrame a)) :=
  Classical.choose_spec (reduction_polynomial_restrict hR (variable_mem_affinoidAlgebra hWeightFrame a) (norm_variable hWeightFrame a) (x := coordinateInField hWeightFrame a))

lemma reducedVariable_mem (a : Fin M) : coordinateReduction hR hWeightFrame a ∈ restrictedSubring hR :=
  ⟨coordinateInField hWeightFrame a, variable_mem_affinoidAlgebra hWeightFrame a, norm_variable hWeightFrame a, reduction_variable_eq hR hWeightFrame a⟩

lemma finite_residue_image (hReductionFinite : T.finiteness h A) :
    Module.Finite (Algebra.adjoin (extensionField P) (Set.range (coordinateReduction hR hWeightFrame)))
      (MvPolynomial (Fin m) (extensionField P)) := by
  classical
  obtain ⟨s, b, hb1, hb⟩ := hReductionFinite
  choose b' hb' using fun i => exists_lift_of_mem_integers (b i) (hb1 i)
  let bb : Fin s → MvPolynomial (Fin m) (extensionField P) := fun i => MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (b' i)
  have hxr : ∀ a, IntegralSubring (T.coordinate h A a) := fun a => by rw [← restrict_variable hR hWeightFrame]; exact isPowerBounded_restrict hR (norm_variable hWeightFrame a)
  refine ⟨⟨Finset.univ.image bb, eq_top_iff.2 fun Gb _ => ?_⟩⟩
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb
  obtain ⟨c, hc1, hlt⟩ := hb (MvPolynomial.map (valuationSubring P).subtype G') fun I => by
    rw [MvPolynomial.coeff_map]; exact norm_le_of_mem_integers _
  choose c' hc' using fun i => exists_lift_of_mem_integers (c i) (hc1 i)
  have e1 : ∀ i, MvPolynomial.aeval (T.coordinate h A) (c i) = MvPolynomial.eval₂
      ((C : P →+* MvPowerSeries (Fin m) P).comp (valuationSubring P).subtype) (T.coordinate h A) (c' i) := by
    intro i
    rw [← hc' i, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have hbi : ∀ i, IntegralSubring ((MvPolynomial.map (valuationSubring P).subtype (b' i) : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P) := fun i I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact norm_le_of_mem_integers _
  have hterm : ∀ i, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (MvPolynomial.aeval (T.coordinate h A) (c i) * ((b i : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P)) = ((MvPolynomial.aeval (coordinateReduction hR hWeightFrame) (MvPolynomial.map
        (IsLocalRing.residue (valuationSubring P)) (c' i)) * bb i : MvPolynomial (Fin m) (extensionField P)) :
          MvPowerSeries (Fin m) (extensionField P)) := by
    intro i
    have hF : ∀ a, ((coordinateReduction hR hWeightFrame a : MvPolynomial (Fin m) (extensionField P)) : MvPowerSeries (Fin m) (extensionField P)) =
        Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.coordinate h A a) := fun a => by rw [reduction_variable_eq, restrict_variable hR hWeightFrame]
    rw [e1 i, ← hb' i, reduction_mul (isPowerBounded_eval₂ _ _ hxr) (hbi i), reduction_eval₂_coe (c' i) _ hxr _ hF,
      reduction_coe_map, MvPolynomial.coe_mul]
  have hint : ∀ i, IntegralSubring (MvPolynomial.aeval (T.coordinate h A) (c i) * ((b i : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P)) := by
    intro i
    rw [e1 i, ← hb' i]; exact isInteger_mul (isPowerBounded_eval₂ _ _ hxr) (hbi i)
  have hG : IntegralSubring ((MvPolynomial.map (valuationSubring P).subtype G' : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P) := fun I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact norm_le_of_mem_integers _
  obtain ⟨hs1, hs2⟩ := reduction_sum Finset.univ _ hint
  have hdiff := isInteger_sub hG hs2
  have h0 := (reduction_eq_zero_iff hdiff).2 fun I =>
    lt_of_le_of_lt (SeriesComposition.norm_coeff_le_supNorm ⟨1, hdiff⟩ I) hlt
  rw [reduction_sub hG hs2, sub_eq_zero, reduction_coe_map, hs1] at h0
  simp_rw [hterm] at h0
  have h0' : ((MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) G' : MvPolynomial (Fin m) (extensionField P)) :
      MvPowerSeries (Fin m) (extensionField P)) = ((∑ i, MvPolynomial.aeval (coordinateReduction hR hWeightFrame)
        (MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (c' i)) * bb i : MvPolynomial (Fin m) (extensionField P)) :
          MvPowerSeries (Fin m) (extensionField P)) := by
    rw [h0]; exact (map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := extensionField P)) _ _).symm
  have h1 := MvPolynomial.coe_inj.1 h0'
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : MvPolynomial.aeval (coordinateReduction hR hWeightFrame) (MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (c' i)) ∈
      Algebra.adjoin (extensionField P) (Set.range (coordinateReduction hR hWeightFrame)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have : MvPolynomial.aeval (coordinateReduction hR hWeightFrame) (MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (c' i)) * bb i =
      (⟨_, hmem⟩ : Algebra.adjoin (extensionField P) (Set.range (coordinateReduction hR hWeightFrame))) • bb i := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m}

lemma extension_surjective : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
  exact ⟨x, T.le₁ hx, hxr⟩

lemma algebraicIndependent_of_gaussNorm {r : ℕ} {z : Fin r → P} (hG : GaussLemma T.K' z) : AlgebraicIndependent T.K' z := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  ext I
  have h := hG.2 (MvPolynomial.map T.K'.subtype Q) (fun J => by
    rw [MvPolynomial.coeff_map]; exact (Q.coeff J).2) I
  have h2 : MvPolynomial.eval₂ T.K'.subtype z Q = 0 := hQ
  rw [MvPolynomial.eval_map, h2, norm_zero, MvPolynomial.coeff_map] at h
  have : ((Q.coeff I : T.K') : P) = 0 := norm_le_zero_iff.1 h
  rw [MvPolynomial.coeff_zero_apply]; exact_mod_cast this

lemma evalAt_mem_integralSubring {T : ReductionSetting p η n n' j} {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → P) (hxs : ∀ a, xs a ∈ baseSet T) : MvPolynomial.eval xs W ∈ baseSet T := by
  rw [MvPolynomial.eval_eq']
  exact Subring.sum_mem _ fun I _ => Subring.mul_mem _ (generator_mem_integralSubring (hW I))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hxs i) _)

variable (hR : RestrictedSeriesData T)
include hR

lemma gaussNorm_eq_of_lift {r : ℕ} (xs : Fin r → T.KK) (hxs : ∀ a, ‖(xs a : P)‖ ≤ 1)
    (F : Fin r → MvPolynomial (Fin m) (extensionField P))
    (hF : ∀ a, (F a : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (xs a)))
    (hind : AlgebraicIndependent (baseField T.K') F) : GaussLemma T.K' (fun a => (xs a : P)) := by
  refine ⟨hxs, fun G hG I => ?_⟩
  have hind' : AlgebraicIndependent (baseField T.K') (fun a => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (xs a))) := by
    have := hind.map' (f := ((MvPolynomial.coeToMvPowerSeries.algHom (extensionField P)).restrictScalars
      (baseField T.K') : MvPolynomial (Fin m) (extensionField P) →ₐ[baseField T.K'] MvPowerSeries (Fin m) (extensionField P)))
      (MvPolynomial.coe_injective _ _)
    convert this using 1
    funext a; rw [← hF a]; rfl
  have h := gaussNorm_eq_of_reduction_ne_zero T.K' extension_surjective (fun a => T.restriction (xs a)) (fun a => isPowerBounded_restrict hR (hxs a)) hind' G hG I
  rw [← restrict_evalAt hR G hG xs, supNorm_restrict hR, coe_evalAt] at h
  exact h

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
