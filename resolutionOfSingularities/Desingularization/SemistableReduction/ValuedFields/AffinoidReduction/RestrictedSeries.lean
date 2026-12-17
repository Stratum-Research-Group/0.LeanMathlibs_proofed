import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PowerBounded
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ResidueExtension
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HullAlgebra
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueMap
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

structure RestrictedSeriesData (T : LiftedReductionData p η n n' j m) : Prop where
  add : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y
  iso : ∀ x, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖x‖
  cst : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1
  sub : ∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK
  restr : ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x)

variable {T : LiftedReductionData p η n n' j m} (hR : RestrictedSeriesData T)
include hR

noncomputable def restrictionHom : T.KK →+* MvPowerSeries (Fin m) P where
  toFun := T.restriction
  map_one' := by rw [hR.cst 1 T.K'.one_mem]; simp
  map_mul' x y := (hR.add x y).2
  map_zero' := by rw [hR.cst 0 T.K'.zero_mem]; simp
  map_add' x y := (hR.add x y).1

lemma restrictHom_apply (x : T.KK) : restrictionHom hR x = T.restriction x := rfl

lemma supNorm_restrict (x : T.KK) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖(x : P)‖ := (hR.iso x).2.2

lemma isPowerBounded_restrict {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : IntegralSubring (T.restriction x) :=
  fun I => (SeriesComposition.norm_coeff_le_supNorm (hR.iso x).1 I).trans ((supNorm_restrict hR x).le.trans hx)

lemma reduction_restrict_eq {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) (hxy : ‖(x : P) - y‖ < 1) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction x) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction y) := by
  refine reduction_eq_of_lt (isPowerBounded_restrict hR hx) (isPowerBounded_restrict hR hy) fun I => ?_
  have e : T.restriction x - T.restriction y = T.restriction (x - y) := by
    rw [← restrictHom_apply hR, ← restrictHom_apply hR, ← restrictHom_apply hR, map_sub]
  rw [e]
  exact lt_of_le_of_lt (SeriesComposition.norm_coeff_le_supNorm (hR.iso _).1 I) (by rw [supNorm_restrict hR]; push_cast; exact hxy)

lemma norm_lt_of_reduction_eq_zero {x : T.KK} (hA : (x : P) ∈ T.toReductionSetting.ambientAlgebra) (hx : ‖(x : P)‖ ≤ 1)
    (h0 : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction x) = 0) : ‖(x : P)‖ < 1 := by
  rw [← supNorm_restrict hR]
  exact supNorm_lt_one_of_reduction_eq_zero (hR.restr x hA) (isPowerBounded_restrict hR hx) h0

lemma reduction_polynomial_restrict {x : T.KK} (hA : (x : P) ∈ T.toReductionSetting.ambientAlgebra) (hx : ‖(x : P)‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (extensionField P), (G : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction x) :=
  reduction_map_polynomial (hR.restr x hA) (isPowerBounded_restrict hR hx)

lemma restrict_root (g : K) : T.restriction ⟨η g, T.L_le g⟩ = T.H.ex ⟨g, trivial⟩ := T.lift_L g

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

def baseSet (T : ReductionSetting p η n n' j) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

def ambientSubalgebra (T : ReductionSetting p η n n' j) : Subring P := (baseSet T).topologicalClosure

lemma coe_affinoidSubalgebra (T : ReductionSetting p η n n' j) : (ambientSubalgebra T : Set P) = T.ambientAlgebra := rfl

lemma generator_mem_integralSubring {T : ReductionSetting p η n n' j} {c : P} (hc : c ∈ T.K') : c ∈ baseSet T :=
  Subring.subset_closure (Or.inl hc)

lemma root_mem_integralSubring {T : ReductionSetting p η n n' j} (g : K) : η g ∈ baseSet T :=
  Subring.subset_closure (Or.inr ⟨g, rfl⟩)

lemma integralSubring_le_affinoidSubalgebra (T : ReductionSetting p η n n' j) : baseSet T ≤ ambientSubalgebra T := Subring.le_topologicalClosure _

lemma isClosed_affinoidSubalgebra (T : ReductionSetting p η n n' j) : IsClosed T.ambientAlgebra := isClosed_closure

lemma mem_affinoidSubalgebra_of_mem_integralSubring {T : ReductionSetting p η n n' j} {c : P} (hc : c ∈ baseSet T) : c ∈ T.ambientAlgebra := integralSubring_le_affinoidSubalgebra T hc

lemma exists_mem_integralSubring_near {T : ReductionSetting p η n n' j} {y : P} (hy : y ∈ T.ambientAlgebra) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ baseSet T, ‖y - z‖ < ε := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨z, hz, by rwa [dist_eq_norm] at hd⟩

lemma integralSubring_le_residueExtension (T : ReductionSetting p η n n' j) : ∀ c ∈ baseSet T, c ∈ fractionField η T.K' := by
  intro c hc
  have : baseSet T ≤ (fractionField η T.K').toSubalgebra.toSubring := by
    rw [baseSet, Subring.closure_le]
    rintro _ (hc | ⟨g, rfl⟩)
    · exact generator_mem_residueExtension hc
    · exact root_mem_residueExtension g
  exact this hc

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} (hR : RestrictedSeriesData T)
include hR

noncomputable def restrictedSubring : Subalgebra (baseField T.K') (MvPolynomial (Fin m) (extensionField P)) where
  carrier := {G | ∃ y : T.KK, (y : P) ∈ T.toReductionSetting.ambientAlgebra ∧ ‖(y : P)‖ ≤ 1 ∧
    (G : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction y)}
  mul_mem' := by
    rintro G G' ⟨y, hy, hy1, hG⟩ ⟨y', hy', hy1', hG'⟩
    refine ⟨y * y', (ambientSubalgebra T.toReductionSetting).mul_mem hy hy', ?_, ?_⟩
    · show ‖(y : P) * y'‖ ≤ 1
      rw [norm_mul]; exact mul_le_one₀ hy1 (norm_nonneg _) hy1'
    · rw [MvPolynomial.coe_mul, hG, hG', (hR.add y y').2, reduction_mul (isPowerBounded_restrict hR hy1) (isPowerBounded_restrict hR hy1')]
  add_mem' := by
    rintro G G' ⟨y, hy, hy1, hG⟩ ⟨y', hy', hy1', hG'⟩
    refine ⟨y + y', (ambientSubalgebra T.toReductionSetting).add_mem hy hy', ?_, ?_⟩
    · show ‖(y : P) + y'‖ ≤ 1
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 hy1')
    · rw [MvPolynomial.coe_add, hG, hG', (hR.add y y').1, reduction_add (isPowerBounded_restrict hR hy1) (isPowerBounded_restrict hR hy1')]
  algebraMap_mem' := by
    rintro ⟨c, hc⟩
    obtain ⟨a, haK, rfl⟩ := mem_residueSubfield_iff.1 hc
    refine ⟨⟨a, T.le₂ haK⟩, mem_affinoidSubalgebra_of_mem_integralSubring (generator_mem_integralSubring haK), norm_le_of_mem_integers a, ?_⟩
    rw [hR.cst ⟨a, T.le₂ haK⟩ haK, reduction_C, MvPolynomial.algebraMap_apply, MvPolynomial.coe_C]
    rfl

noncomputable def evalExtension {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) : T.KK :=
  ∑ I ∈ W.support, (⟨W.coeff I, T.le₂ (hW I)⟩ : T.KK) * ∏ i, xs i ^ I i

omit hR in
lemma coe_evalAt {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) : (evalExtension W hW xs : P) = MvPolynomial.eval (fun a => (xs a : P)) W := by
  rw [evalExtension, MvPolynomial.eval_eq']
  push_cast
  rfl

lemma restrict_evalAt {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) :
    T.restriction (evalExtension W hW xs) = MvPolynomial.eval₂ C (fun a => T.restriction (xs a)) W := by
  rw [← restrictHom_apply hR, evalExtension, map_sum, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_prod, restrictHom_apply, hR.cst _ (hW I)]
  simp only [map_pow, restrictHom_apply]

omit hR in
lemma evalAt_mem_affinoidSubalgebra {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) (hxs : ∀ a, (xs a : P) ∈ T.toReductionSetting.ambientAlgebra) :
    (evalExtension W hW xs : P) ∈ T.toReductionSetting.ambientAlgebra := by
  rw [coe_evalAt, MvPolynomial.eval_eq']
  refine Subring.sum_mem (ambientSubalgebra T.toReductionSetting) fun I _ => Subring.mul_mem _ (mem_affinoidSubalgebra_of_mem_integralSubring (generator_mem_integralSubring (hW I)))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hxs i) _)

lemma reduction_restrict_evalAt {r : ℕ} (xs : Fin r → T.KK) (hxs : ∀ a, ‖(xs a : P)‖ ≤ 1)
    (F : Fin r → MvPolynomial (Fin m) (extensionField P))
    (hF : ∀ a, (F a : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (xs a)))
    (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1)
    (W' : MvPolynomial (Fin r) (valuationSubring P)) (W₀ : MvPolynomial (Fin r) (baseField T.K'))
    (hW' : MvPolynomial.map (valuationSubring P).subtype W' = W)
    (hW₀ : MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) W' = MvPolynomial.map (baseField T.K').subtype W₀) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (evalExtension W (fun I => (hW I).1) xs)) =
      ((MvPolynomial.aeval F W₀ : MvPolynomial (Fin m) (extensionField P)) : MvPowerSeries (Fin m) (extensionField P)) := by
  rw [restrict_evalAt hR, ← hW', MvPolynomial.eval₂_map, reduction_eval₂ W' _ fun a => isPowerBounded_restrict hR (hxs a)]
  simp_rw [← hF]
  rw [← MvPolynomial.eval₂_map, hW₀, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_apply, MvPolynomial.coe_C]
  rfl

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
