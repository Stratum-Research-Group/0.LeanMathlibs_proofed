import Desingularization.LogResolution.OrthonormalFrames.Reduction
import Desingularization.LogResolution.OrthonormalFrames.InSpanOfImage
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

namespace LiftedTaylor
section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type}

def CoeffsInUnitBall (F : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I F‖ ≤ 1

lemma coeffsInUnitBall_C {a : Q} (ha : ‖a‖ ≤ 1) : CoeffsInUnitBall (C a : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

lemma coeffsInUnitBall_one : CoeffsInUnitBall (1 : MvPowerSeries σ Q) := by
  simpa using coeffsInUnitBall_C (σ := σ) (a := (1 : Q)) (by simp)

lemma coeffsInUnitBall_zero : CoeffsInUnitBall (0 : MvPowerSeries σ Q) := fun I => by simp

lemma coeffsInUnitBall_add {F G : MvPowerSeries σ Q} (hF : CoeffsInUnitBall F) (hG : CoeffsInUnitBall G) : CoeffsInUnitBall (F + G) := fun I => by
  rw [map_add]
  exact norm_add_le_one (hF I) (hG I)

lemma coeffsInUnitBall_mul {F G : MvPowerSeries σ Q} (hF : CoeffsInUnitBall F) (hG : CoeffsInUnitBall G) : CoeffsInUnitBall (F * G) := fun I => by
  classical
  rw [coeff_mul]
  exact (UnitBallResidue.norm_sum_le_one_and_residue_sum _ _ fun p _ => norm_mul_le_one (hF p.1) (hG p.2)).1

lemma reduction_one : reduction (1 : MvPowerSeries σ Q) = 1 := by
  have h := reduction_C (σ := σ) (a := (1 : Q)) (by simp)
  rwa [map_one, residue_one, map_one] at h

lemma reduction_zero : reduction (0 : MvPowerSeries σ Q) = 0 := by
  ext I
  change residue (coeff I (0 : MvPowerSeries σ Q)) = coeff I (0 : MvPowerSeries σ (Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
  simp [residue_zero]

lemma coeffsInUnitBall_prod_and_reduction_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, CoeffsInUnitBall (f i)) :
    CoeffsInUnitBall (∏ i ∈ s, f i) ∧ reduction (∏ i ∈ s, f i) = ∏ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨coeffsInUnitBall_one, reduction_one⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨coeffsInUnitBall_mul h1 i1, by rw [reduction_mul h1 i1, i2]⟩

lemma coeffsInUnitBall_sum_and_reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, CoeffsInUnitBall (f i)) :
    CoeffsInUnitBall (∑ i ∈ s, f i) ∧ reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨coeffsInUnitBall_zero, reduction_zero⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨coeffsInUnitBall_add h1 i1, by rw [reduction_add h1 i1, i2]⟩

lemma coeffsInUnitBall_pow_and_reduction_pow {F : MvPowerSeries σ Q} (hF : CoeffsInUnitBall F) (n : ℕ) : CoeffsInUnitBall (F ^ n) ∧ reduction (F ^ n) = reduction F ^ n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨coeffsInUnitBall_one, reduction_one⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨coeffsInUnitBall_mul ih.1 hF, by rw [reduction_mul ih.1 hF, ih.2]⟩

theorem reduction_aeval {τ : Type} (f : τ → MvPowerSeries σ Q) (hf : ∀ l, CoeffsInUnitBall (f l))
    (G : MvPolynomial τ Q) (hG : ∀ d, ‖G.coeff d‖ ≤ 1) (P : MvPolynomial τ (Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
    (hP : ∀ d, P.coeff d = residue (G.coeff d)) :
    CoeffsInUnitBall (MvPolynomial.aeval f G) ∧
      reduction (MvPolynomial.aeval f G) = MvPolynomial.aeval (fun l => reduction (f l)) P := by
  classical
  have e1 : MvPolynomial.aeval f G =
      ∑ d ∈ G.support ∪ P.support, C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [MvPolynomial.aeval_def, UnitBallResidue.eval₂_eq_sum_of_support_subset _ _ _ (G.support ∪ P.support) Finset.subset_union_left]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have e2 : MvPolynomial.aeval (fun l => reduction (f l)) P =
      ∑ d ∈ G.support ∪ P.support, C (P.coeff d) * ∏ i ∈ d.support, reduction (f i) ^ d i := by
    rw [MvPolynomial.aeval_def, UnitBallResidue.eval₂_eq_sum_of_support_subset _ _ _ (G.support ∪ P.support) Finset.subset_union_right]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have ht : ∀ d : τ →₀ ℕ, CoeffsInUnitBall (C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i) ∧
      reduction (C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i) =
        C (P.coeff d) * ∏ i ∈ d.support, reduction (f i) ^ d i := by
    intro d
    have hp := coeffsInUnitBall_prod_and_reduction_prod d.support (fun i => f i ^ d i) fun i _ => (coeffsInUnitBall_pow_and_reduction_pow (hf i) (d i)).1
    refine ⟨coeffsInUnitBall_mul (coeffsInUnitBall_C (hG d)) hp.1, ?_⟩
    rw [reduction_mul (coeffsInUnitBall_C (hG d)) hp.1, reduction_C (hG d), hp.2, hP d]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (coeffsInUnitBall_pow_and_reduction_pow (hf i) (d i)).2
  have hs := coeffsInUnitBall_sum_and_reduction_sum (G.support ∪ P.support) _ fun d _ => (ht d).1
  rw [e1, e2]
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  exact Finset.sum_congr rfl fun d _ => (ht d).2
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

theorem exists_common_pointEmbedding_combination : ∀ (N : ℕ) (x : Fin N → E.Q), (∀ b, InSpanOfImage L M (x b)) →
    ∃ (r : ℕ) (A : Fin N → Fin r → E.Q) (g : Fin r → M), (∀ b l, A b l ∈ L.K') ∧
      ∀ b, x b = ∑ l, A b l * L.η (g l)
  | 0, _, _ => ⟨0, fun b => b.elim0, Fin.elim0, fun b => b.elim0, fun b => b.elim0⟩
  | N + 1, x, hx => by
    obtain ⟨r0, a0, g0, ha0, h0⟩ := hx 0
    obtain ⟨r, A, g, hA, hr⟩ := exists_common_pointEmbedding_combination N (Fin.tail x) fun b => hx b.succ
    refine ⟨r0 + r, Fin.cons (α := fun _ => Fin (r0 + r) → E.Q) (Fin.append a0 0)
      (fun b => Fin.append 0 (A b)), Fin.append g0 g, ?_, ?_⟩
    · intro b l
      refine Fin.cases ?_ (fun b => ?_) b <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
        simp [Fin.append_left, Fin.append_right, ha0, hA]
    · intro b
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [h0, Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
      · rw [show x b.succ = Fin.tail x b from rfl, hr b, Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
end
end LiftedTaylor
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
