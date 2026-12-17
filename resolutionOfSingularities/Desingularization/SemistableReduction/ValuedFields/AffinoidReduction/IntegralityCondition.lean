import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.OrthonormalReduction
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.WeightedElements
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

namespace RestrictedIntegrality
section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type}

def IntegralityCondition (F : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I F‖ ≤ 1

lemma isIntegral_C {a : Q} (ha : ‖a‖ ≤ 1) : IntegralityCondition (C a : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · simp

lemma isIntegral_one : IntegralityCondition (1 : MvPowerSeries σ Q) := by
  simpa using isIntegral_C (σ := σ) (a := (1 : Q)) (by simp)

lemma isIntegral_zero : IntegralityCondition (0 : MvPowerSeries σ Q) := fun I => by simp

lemma isIntegral_add {F G : MvPowerSeries σ Q} (hF : IntegralityCondition F) (hG : IntegralityCondition G) : IntegralityCondition (F + G) := fun I => by
  rw [map_add]; exact norm_add_le_one (hF I) (hG I)

lemma isIntegral_mul {F G : MvPowerSeries σ Q} (hF : IntegralityCondition F) (hG : IntegralityCondition G) : IntegralityCondition (F * G) := fun I => by
  classical
  rw [coeff_mul]; exact (PolynomialEvaluation.sum_eq _ _ fun p _ => norm_mul_le_one (hF p.1) (hG p.2)).1

lemma map_one : reduction (1 : MvPowerSeries σ Q) = 1 := by
  have := reduction_C (σ := σ) (a := (1 : Q)) (by simp)
  rwa [_root_.map_one, residue_one, _root_.map_one] at this

lemma map_zero : reduction (0 : MvPowerSeries σ Q) = 0 := by
  ext I
  change residuePolynomial (coeff I (0 : MvPowerSeries σ Q)) = coeff I (0 : MvPowerSeries σ (residue Q))
  simp [residue_zero]

lemma isIntegral_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    IntegralityCondition (∏ i ∈ s, f i) ∧ reduction (∏ i ∈ s, f i) = ∏ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨isIntegral_one, map_one⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨isIntegral_mul h1 i1, by rw [reduction_mul h1 i1, i2]⟩

lemma isIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    IntegralityCondition (∑ i ∈ s, f i) ∧ reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨isIntegral_zero, map_zero⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨isIntegral_add h1 i1, by rw [reduction_add h1 i1, i2]⟩

lemma isIntegral_pow {F : MvPowerSeries σ Q} (hF : IntegralityCondition F) (n : ℕ) : IntegralityCondition (F ^ n) ∧ reduction (F ^ n) = reduction F ^ n := by
  classical
  induction n with
  | zero => simp only [pow_zero]; exact ⟨isIntegral_one, map_one⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ⟨isIntegral_mul ih.1 hF, by rw [reduction_mul ih.1 hF, ih.2]⟩

theorem map_aeval {τ : Type} (f : τ → MvPowerSeries σ Q) (hf : ∀ l, IntegralityCondition (f l))
    (G : MvPolynomial τ Q) (hG : ∀ d, ‖G.coeff d‖ ≤ 1) (P : MvPolynomial τ (residue Q))
    (hP : ∀ d, P.coeff d = residuePolynomial (G.coeff d)) :
    IntegralityCondition (MvPolynomial.aeval f G) ∧
      reduction (MvPolynomial.aeval f G) = MvPolynomial.aeval (fun l => reduction (f l)) P := by
  classical
  have e1 : MvPolynomial.aeval f G =
      ∑ d ∈ G.support ∪ P.support, C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [MvPolynomial.aeval_def, PolynomialEvaluation.eval₂_eq_of_subset _ _ _ (G.support ∪ P.support) Finset.subset_union_left]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have e2 : MvPolynomial.aeval (fun l => reduction (f l)) P =
      ∑ d ∈ G.support ∪ P.support, C (P.coeff d) * ∏ i ∈ d.support, reduction (f i) ^ d i := by
    rw [MvPolynomial.aeval_def, PolynomialEvaluation.eval₂_eq_of_subset _ _ _ (G.support ∪ P.support) Finset.subset_union_right]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have ht : ∀ d : τ →₀ ℕ, IntegralityCondition (C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i) ∧
      reduction (C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i) =
        C (P.coeff d) * ∏ i ∈ d.support, reduction (f i) ^ d i := by
    intro d
    have hp := isIntegral_prod d.support (fun i => f i ^ d i) fun i _ => (isIntegral_pow (hf i) (d i)).1
    refine ⟨isIntegral_mul (isIntegral_C (hG d)) hp.1, ?_⟩
    rw [reduction_mul (isIntegral_C (hG d)) hp.1, reduction_C (hG d), hp.2, hP d]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (isIntegral_pow (hf i) (d i)).2
  have hs := isIntegral_sum (G.support ∪ P.support) _ fun d _ => (ht d).1
  rw [e1, e2]
  refine ⟨hs.1, ?_⟩
  rw [hs.2]; exact Finset.sum_congr rfl fun d _ => (ht d).2
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

theorem merge_eq : ∀ (N : ℕ) (x : Fin N → E.Q), (∀ b, IsOfWeight L M (x b)) →
    ∃ (r : ℕ) (A : Fin N → Fin r → E.Q) (g : Fin r → M), (∀ b l, A b l ∈ L.K') ∧
      ∀ b, x b = ∑ l, A b l * L.η (g l)
  | 0, _, _ => ⟨0, fun b => b.elim0, Fin.elim0, fun b => b.elim0, fun b => b.elim0⟩
  | N + 1, x, hx => by
    obtain ⟨r0, a0, g0, ha0, h0⟩ := hx 0
    obtain ⟨r, A, g, hA, hr⟩ := merge_eq N (Fin.tail x) fun b => hx b.succ
    refine ⟨r0 + r, Fin.cons (α := fun _ => Fin (r0 + r) → E.Q) (Fin.append a0 0)
      (fun b => Fin.append 0 (A b)), Fin.append g0 g, ?_, ?_⟩
    · intro b l
      refine Fin.cases ?_ (fun b => ?_) b <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
        simp [Fin.append_left, Fin.append_right, ha0, hA]
    · intro b
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [h0, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
      · rw [show x b.succ = Fin.tail x b from rfl, hr b, Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
end
end RestrictedIntegrality
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
