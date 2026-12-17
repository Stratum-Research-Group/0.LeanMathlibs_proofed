import Desingularization.LogResolution.OrthonormalFrames.ResidueSubfieldReduction
import Desingularization.LogResolution.OrthonormalFrames.AdjoinRangeTranscendence
import Desingularization.LogResolution.OrthonormalFrames.CompletedSeriesConstantSubfield
import Desingularization.LogResolution.IsometricExtensions.NormResidueField
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

structure RestrictTaylorProperties (T : SettingWithHull p η n n' j m) : Prop where
  add : ∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y
  iso : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖
  cst : ∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1
  sub : ∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK
  restr : ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x)

variable {T : SettingWithHull p η n n' j m} (hR : RestrictTaylorProperties T)
include hR

noncomputable def restrictTaylorHom : T.KK →+* MvPowerSeries (Fin m) P where
  toFun := T.restrictTaylor
  map_one' := by rw [hR.cst 1 T.K'.one_mem]; simp
  map_mul' x y := (hR.add x y).2
  map_zero' := by rw [hR.cst 0 T.K'.zero_mem]; simp
  map_add' x y := (hR.add x y).1

lemma restrictTaylorHom_apply (x : T.KK) : restrictTaylorHom hR x = T.restrictTaylor x := rfl

lemma supNorm_restrictTaylor (x : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖(x : P)‖ := (hR.iso x).2.2

lemma hasIntegralCoeffs_restrictTaylor {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restrictTaylor x) :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hR.iso x).1 I).trans ((supNorm_restrictTaylor hR x).le.trans hx)

lemma reduction_restrictTaylor_eq_of_norm_sub_lt_one {x y : T.KK} (hx : ‖(x : P)‖ ≤ 1) (hy : ‖(y : P)‖ ≤ 1) (hxy : ‖(x : P) - y‖ < 1) :
    Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor x) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor y) := by
  refine Desingularization.NilpotentDerivations.Reduction.reduction_eq_of_norm_coeff_sub_lt_one (hasIntegralCoeffs_restrictTaylor hR hx) (hasIntegralCoeffs_restrictTaylor hR hy) fun I => ?_
  have e : T.restrictTaylor x - T.restrictTaylor y = T.restrictTaylor (x - y) := by
    rw [← restrictTaylorHom_apply hR, ← restrictTaylorHom_apply hR, ← restrictTaylorHom_apply hR, map_sub]
  rw [e]
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hR.iso _).1 I) (by rw [supNorm_restrictTaylor hR]; push_cast; exact hxy)

lemma norm_lt_one_of_reduction_restrictTaylor_eq_zero {x : T.KK} (hA : (x : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) (hx : ‖(x : P)‖ ≤ 1)
    (h0 : Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor x) = 0) : ‖(x : P)‖ < 1 := by
  rw [← supNorm_restrictTaylor hR]
  exact supNorm_lt_one_of_reduction_eq_zero (hR.restr x hA) (hasIntegralCoeffs_restrictTaylor hR hx) h0

lemma exists_mvPolynomial_eq_reduction_restrictTaylor {x : T.KK} (hA : (x : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) (hx : ‖(x : P)‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P), (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor x) :=
  exists_mvPolynomial_eq_reduction_of_isRestricted (hR.restr x hA) (hasIntegralCoeffs_restrictTaylor hR hx)

lemma restrictTaylor_apply_eq_expansion (g : K) : T.restrictTaylor ⟨η g, T.L_le g⟩ = T.H.ex ⟨g, trivial⟩ := T.lift_L g

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

def generatedSubring (T : UltrametricSetting p η n n' j) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

def adjoinRangeClosureSubring (T : UltrametricSetting p η n n' j) : Subring P := (generatedSubring T).topologicalClosure

lemma coe_adjoinRangeClosureSubring (T : UltrametricSetting p η n n' j) : (adjoinRangeClosureSubring T : Set P) = T.adjoinRangeClosure := rfl

lemma mem_generatedSubring_of_mem_coeffField {T : UltrametricSetting p η n n' j} {c : P} (hc : c ∈ T.K') : c ∈ generatedSubring T :=
  Subring.subset_closure (Or.inl hc)

lemma apply_mem_generatedSubring {T : UltrametricSetting p η n n' j} (g : K) : η g ∈ generatedSubring T :=
  Subring.subset_closure (Or.inr ⟨g, rfl⟩)

lemma generatedSubring_le_adjoinRangeClosureSubring (T : UltrametricSetting p η n n' j) : generatedSubring T ≤ adjoinRangeClosureSubring T := Subring.le_topologicalClosure _

lemma isClosed_adjoinRangeClosure (T : UltrametricSetting p η n n' j) : IsClosed T.adjoinRangeClosure := isClosed_closure

lemma mem_adjoinRangeClosure_of_mem_generatedSubring {T : UltrametricSetting p η n n' j} {c : P} (hc : c ∈ generatedSubring T) : c ∈ T.adjoinRangeClosure := generatedSubring_le_adjoinRangeClosureSubring T hc

lemma exists_mem_generatedSubring_norm_sub_lt {T : UltrametricSetting p η n n' j} {y : P} (hy : y ∈ T.adjoinRangeClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ generatedSubring T, ‖y - z‖ < ε := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨z, hz, by rwa [dist_eq_norm] at hd⟩

lemma mem_adjoinRange_of_mem_generatedSubring (T : UltrametricSetting p η n n' j) : ∀ c ∈ generatedSubring T, c ∈ adjoinRange η T.K' := by
  intro c hc
  have : generatedSubring T ≤ (adjoinRange η T.K').toSubalgebra.toSubring := by
    rw [generatedSubring, Subring.closure_le]
    rintro _ (hc | ⟨g, rfl⟩)
    · exact mem_adjoinRange_of_mem hc
    · exact apply_mem_adjoinRange g
  exact this hc

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} (hR : RestrictTaylorProperties T)
include hR

noncomputable def reductionSubalgebra : Subalgebra (residueSubfield T.K') (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) where
  carrier := {G | ∃ y : T.KK, (y : P) ∈ T.toUltrametricSetting.adjoinRangeClosure ∧ ‖(y : P)‖ ≤ 1 ∧
    (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor y)}
  mul_mem' := by
    rintro G G' ⟨y, hy, hy1, hG⟩ ⟨y', hy', hy1', hG'⟩
    refine ⟨y * y', (adjoinRangeClosureSubring T.toUltrametricSetting).mul_mem hy hy', ?_, ?_⟩
    · show ‖(y : P) * y'‖ ≤ 1
      rw [norm_mul]; exact mul_le_one₀ hy1 (norm_nonneg _) hy1'
    · rw [MvPolynomial.coe_mul, hG, hG', (hR.add y y').2, Desingularization.NilpotentDerivations.Reduction.reduction_mul (hasIntegralCoeffs_restrictTaylor hR hy1) (hasIntegralCoeffs_restrictTaylor hR hy1')]
  add_mem' := by
    rintro G G' ⟨y, hy, hy1, hG⟩ ⟨y', hy', hy1', hG'⟩
    refine ⟨y + y', (adjoinRangeClosureSubring T.toUltrametricSetting).add_mem hy hy', ?_, ?_⟩
    · show ‖(y : P) + y'‖ ≤ 1
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 hy1')
    · rw [MvPolynomial.coe_add, hG, hG', (hR.add y y').1, Desingularization.NilpotentDerivations.Reduction.reduction_add (hasIntegralCoeffs_restrictTaylor hR hy1) (hasIntegralCoeffs_restrictTaylor hR hy1')]
  algebraMap_mem' := by
    rintro ⟨c, hc⟩
    obtain ⟨a, haK, rfl⟩ := mem_residueSubfield.1 hc
    refine ⟨⟨a, T.le₂ haK⟩, mem_adjoinRangeClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField haK), Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one a, ?_⟩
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

lemma restrictTaylor_evalAmbient {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) :
    T.restrictTaylor (evalAmbient W hW xs) = MvPolynomial.eval₂ C (fun a => T.restrictTaylor (xs a)) W := by
  rw [← restrictTaylorHom_apply hR, evalAmbient, map_sum, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_prod, restrictTaylorHom_apply, hR.cst _ (hW I)]
  simp only [map_pow, restrictTaylorHom_apply]

omit hR in
lemma evalAmbient_mem_adjoinRangeClosure {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → T.KK) (hxs : ∀ a, (xs a : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) :
    (evalAmbient W hW xs : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := by
  rw [coe_evalAmbient, MvPolynomial.eval_eq']
  refine Subring.sum_mem (adjoinRangeClosureSubring T.toUltrametricSetting) fun I _ => Subring.mul_mem _ (mem_adjoinRangeClosure_of_mem_generatedSubring (mem_generatedSubring_of_mem_coeffField (hW I)))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hxs i) _)

lemma reduction_restrictTaylor_evalAmbient {r : ℕ} (xs : Fin r → T.KK) (hxs : ∀ a, ‖(xs a : P)‖ ≤ 1)
    (F : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hF : ∀ a, (F a : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (xs a)))
    (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1)
    (W' : MvPolynomial (Fin r) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (W₀ : MvPolynomial (Fin r) (residueSubfield T.K'))
    (hW' : MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype W' = W)
    (hW₀ : MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) W' = MvPolynomial.map (residueSubfield T.K').subtype W₀) :
    Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (evalAmbient W (fun I => (hW I).1) xs)) =
      ((MvPolynomial.aeval F W₀ : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  rw [restrictTaylor_evalAmbient hR, ← hW', MvPolynomial.eval₂_map, reduction_eval₂ W' _ fun a => hasIntegralCoeffs_restrictTaylor hR (hxs a)]
  simp_rw [← hF]
  rw [← MvPolynomial.eval₂_map, hW₀, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_apply, MvPolynomial.coe_C]
  rfl

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
