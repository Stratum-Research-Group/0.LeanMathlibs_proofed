import Desingularization.SemistableReduction.InitialFrames.IntegralSeries
import Desingularization.SemistableReduction.InitialFrames.Compositum
import Desingularization.SemistableReduction.InitialFrames.ConstantSubfield
import Desingularization.SemistableReduction.TaylorPolydiscs.ValuationResidue
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

structure RestrictionProperties (T : HullSetting p η n n' j m) : Prop where
  add : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y
  iso : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restriction x) = ‖x‖
  cst : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1
  sub : ∀ x ∈ T.toTangentSetting.adjoinClosure, x ∈ T.KK
  restr : ∀ x : T.KK, x.1 ∈ T.toTangentSetting.adjoinClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restriction x)

variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)
include hR

noncomputable def restrictionRingHom : T.KK →+* MvPowerSeries (Fin m) P where
  toFun := T.restriction
  map_one' := by rw [hR.cst 1 T.K'.one_mem]; simp
  map_mul' x y := (hR.add x y).2
  map_zero' := by rw [hR.cst 0 T.K'.zero_mem]; simp
  map_add' x y := (hR.add x y).1

lemma restrictionRingHom_apply (x : T.KK) : restrictionRingHom hR x = T.restriction x := rfl

lemma supNorm_restriction_eq_norm (x : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (T.restriction x) = ‖(x : P)‖ := (hR.iso x).2.2

lemma isIntegralSeries_restriction {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restriction x) :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hR.iso x).1 I).trans ((supNorm_restriction_eq_norm hR x).le.trans hx)

lemma reduction_restriction_eq_of_norm_sub_lt_one {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) (hxy : ‖(x : P) - y‖ < 1) :
    Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction x) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction y) := by
  refine Desingularization.NilpotentDerivations.Reduction.reduction_eq_of_norm_coeff_sub_lt_one (isIntegralSeries_restriction hR hx) (isIntegralSeries_restriction hR hy) fun I => ?_
  have e : T.restriction x - T.restriction y = T.restriction (x - y) := by
    rw [← restrictionRingHom_apply hR, ← restrictionRingHom_apply hR, ← restrictionRingHom_apply hR, map_sub]
  rw [e]
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hR.iso _).1 I) (by rw [supNorm_restriction_eq_norm hR]; push_cast; exact hxy)

lemma norm_lt_one_of_reduction_restriction_eq_zero {x : T.KK} (hA : (x : P) ∈ T.toTangentSetting.adjoinClosure) (hx : ‖(x : P)‖ ≤ 1)
    (h0 : Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction x) = 0) : ‖(x : P)‖ < 1 := by
  rw [← supNorm_restriction_eq_norm hR]
  exact supNorm_lt_one_of_reduction_eq_zero (hR.restr x hA) (isIntegralSeries_restriction hR hx) h0

lemma exists_mvPolynomial_eq_reduction_restriction {x : T.KK} (hA : (x : P) ∈ T.toTangentSetting.adjoinClosure) (hx : ‖(x : P)‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P), (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction x) :=
  exists_mvPolynomial_eq_reduction_of_isRestricted (hR.restr x hA) (isIntegralSeries_restriction hR hx)

lemma restriction_map_eq_hull_expansion (g : K) : T.restriction ⟨η g, T.L_le g⟩ = T.H.ex ⟨g, trivial⟩ := T.lift_L g

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

def generatedSubring (T : TangentSetting p η n n' j) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

def adjoinClosureSubring (T : TangentSetting p η n n' j) : Subring P := (generatedSubring T).topologicalClosure

lemma coe_adjoinClosureSubring (T : TangentSetting p η n n' j) : (adjoinClosureSubring T : Set P) = T.adjoinClosure := rfl

lemma mem_generatedSubring_of_mem_coeffField {T : TangentSetting p η n n' j} {c : P} (hc : c ∈ T.K') : c ∈ generatedSubring T :=
  Subring.subset_closure (Or.inl hc)

lemma map_mem_generatedSubring {T : TangentSetting p η n n' j} (g : K) : η g ∈ generatedSubring T :=
  Subring.subset_closure (Or.inr ⟨g, rfl⟩)

lemma generatedSubring_le_adjoinClosureSubring (T : TangentSetting p η n n' j) : generatedSubring T ≤ adjoinClosureSubring T := Subring.le_topologicalClosure _

lemma isClosed_adjoinClosure (T : TangentSetting p η n n' j) : IsClosed T.adjoinClosure := isClosed_closure

lemma mem_adjoinClosure_of_mem_generatedSubring {T : TangentSetting p η n n' j} {c : P} (hc : c ∈ generatedSubring T) : c ∈ T.adjoinClosure := generatedSubring_le_adjoinClosureSubring T hc

lemma exists_mem_generatedSubring_norm_sub_lt {T : TangentSetting p η n n' j} {y : P} (hy : y ∈ T.adjoinClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ generatedSubring T, ‖y - z‖ < ε := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨z, hz, by rwa [dist_eq_norm] at hd⟩

lemma mem_compositum_of_mem_generatedSubring (T : TangentSetting p η n n' j) : ∀ c ∈ generatedSubring T, c ∈ compositum η T.K' := by
  intro c hc
  have : generatedSubring T ≤ (compositum η T.K').toSubalgebra.toSubring := by
    rw [generatedSubring, Subring.closure_le]
    rintro _ (hc | ⟨g, rfl⟩)
    · exact mem_compositum_of_mem_subfield hc
    · exact map_mem_compositum g
  exact this hc

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)
include hR

noncomputable def reductionSubalgebra : Subalgebra (residueSubfield T.K') (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) where
  carrier := {G | ∃ y : T.KK, (y : P) ∈ T.toTangentSetting.adjoinClosure ∧ ‖(y : P)‖ ≤ 1 ∧
    (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction y)}
  mul_mem' := by
    rintro G G' ⟨y, hy, hy1, hG⟩ ⟨y', hy', hy1', hG'⟩
    refine ⟨y * y', (adjoinClosureSubring T.toTangentSetting).mul_mem hy hy', ?_, ?_⟩
    · show ‖(y : P) * y'‖ ≤ 1
      rw [norm_mul]; exact mul_le_one₀ hy1 (norm_nonneg _) hy1'
    · rw [MvPolynomial.coe_mul, hG, hG', (hR.add y y').2, Desingularization.NilpotentDerivations.Reduction.reduction_mul (isIntegralSeries_restriction hR hy1) (isIntegralSeries_restriction hR hy1')]
  add_mem' := by
    rintro G G' ⟨y, hy, hy1, hG⟩ ⟨y', hy', hy1', hG'⟩
    refine ⟨y + y', (adjoinClosureSubring T.toTangentSetting).add_mem hy hy', ?_, ?_⟩
    · show ‖(y : P) + y'‖ ≤ 1
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 hy1')
    · rw [MvPolynomial.coe_add, hG, hG', (hR.add y y').1, Desingularization.NilpotentDerivations.Reduction.reduction_add (isIntegralSeries_restriction hR hy1) (isIntegralSeries_restriction hR hy1')]
  algebraMap_mem' := by
    rintro ⟨c, hc⟩
    obtain ⟨a, haK, rfl⟩ := mem_residueSubfield_iff.1 hc
    refine ⟨⟨a, T.le₂ haK⟩, mem_adjoinClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField haK), Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one a, ?_⟩
    rw [hR.cst ⟨a, T.le₂ haK⟩ haK, Desingularization.NilpotentDerivations.Reduction.reduction_C, MvPolynomial.algebraMap_apply, MvPolynomial.coe_C]
    rfl

noncomputable def evalAmbient {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) : T.KK :=
  ∑ I ∈ W.support, (⟨W.coeff I, T.le₂ (hW I)⟩ : T.KK) * ∏ i, xs i ^ I i

omit hR in
lemma coe_evalAmbient {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) : (evalAmbient W hW xs : P) = MvPolynomial.eval (fun a => (xs a : P)) W := by
  rw [evalAmbient, MvPolynomial.eval_eq']
  push_cast
  rfl

lemma restriction_evalAmbient {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) :
    T.restriction (evalAmbient W hW xs) = MvPolynomial.eval₂ C (fun a => T.restriction (xs a)) W := by
  rw [← restrictionRingHom_apply hR, evalAmbient, map_sum, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_prod, restrictionRingHom_apply, hR.cst _ (hW I)]
  simp only [map_pow, restrictionRingHom_apply]

omit hR in
lemma evalAmbient_mem_adjoinClosure {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) (hxs : ∀ a, (xs a : P) ∈ T.toTangentSetting.adjoinClosure) :
    (evalAmbient W hW xs : P) ∈ T.toTangentSetting.adjoinClosure := by
  rw [coe_evalAmbient, MvPolynomial.eval_eq']
  refine Subring.sum_mem (adjoinClosureSubring T.toTangentSetting) fun I _ => Subring.mul_mem _ (mem_adjoinClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField (hW I)))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hxs i) _)

lemma reduction_restriction_evalAmbient {r : ℕ} (xs : Fin r → T.KK) (hxs : ∀ a, ‖(xs a : P)‖ ≤ 1)
    (F : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hF : ∀ a, (F a : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (xs a)))
    (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1)
    (W' : MvPolynomial (Fin r) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (W₀ : MvPolynomial (Fin r) (residueSubfield T.K'))
    (hW' : MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype W' = W)
    (hW₀ : MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) W' = MvPolynomial.map (residueSubfield T.K').subtype W₀) :
    Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (evalAmbient W (fun I => (hW I).1) xs)) =
      ((MvPolynomial.aeval F W₀ : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  rw [restriction_evalAmbient hR, ← hW', MvPolynomial.eval₂_map, reduction_eval₂ W' _ fun a => isIntegralSeries_restriction hR (hxs a)]
  simp_rw [← hF]
  rw [← MvPolynomial.eval₂_map, hW₀, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_apply, MvPolynomial.coe_C]
  rfl

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
