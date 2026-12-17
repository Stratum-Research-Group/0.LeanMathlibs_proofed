import Desingularization.LogResolution.UniformizationStates.BestApproximation
import Desingularization.HahnEmbedding.TensorProductDomain
open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem mem_valuationSubring_iff_norm_le_one {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

open Classical in
noncomputable def residue (x : F) : Desingularization.NonarchimedeanAnalysis.NormResidueField F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

theorem residue_eq_residue_valuationSubring {x : F} (h : ‖x‖ ≤ 1) : residue x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ := by
  unfold residue; rw [dif_pos h]

theorem isUnit_valuationSubring_iff_norm_eq_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h1 := mem_valuationSubring_iff_norm_le_one.1 a.2
    have h2 := mem_valuationSubring_iff_norm_le_one.1 b.2
    have h3 : (a : F) * (b : F) = 1 := congrArg Subtype.val hb
    have h4 : ‖(a : F)‖ * ‖(b : F)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (a : F), norm_nonneg (b : F)]
  · intro h
    have ha : (a : F) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    exact ⟨⟨a, ⟨(a : F)⁻¹, mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ ha), Subtype.ext (inv_mul_cancel₀ ha)⟩, rfl⟩

theorem residue_eq_zero_iff {x : F} (h : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq_residue_valuationSubring h, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_valuationSubring_iff_norm_eq_one]
  exact ⟨fun h' => lt_of_le_of_ne h h', fun h' => h'.ne⟩

theorem residue_ne_zero_iff {x : F} (h : ‖x‖ ≤ 1) : residue x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, residue_eq_zero_iff h]
  exact ⟨fun h' => le_antisymm h (not_lt.1 h'), fun h' => by rw [h']; exact lt_irrefl 1⟩

theorem residue_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  rw [residue_eq_residue_valuationSubring hx, residue_eq_residue_valuationSubring hy, residue_eq_residue_valuationSubring hxy, ← map_add]; rfl

theorem residue_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  rw [residue_eq_residue_valuationSubring hx, residue_eq_residue_valuationSubring hy, residue_eq_residue_valuationSubring hxy, ← map_mul]; rfl

theorem residue_one : residue (1 : F) = 1 := by
  rw [residue_eq_residue_valuationSubring (by rw [norm_one]), ← map_one (IsLocalRing.residue _)]; rfl

theorem residue_zero : residue (0 : F) = 0 := by
  rw [residue_eq_residue_valuationSubring (by rw [norm_zero]; exact zero_le_one), ← map_zero (IsLocalRing.residue _)]; rfl

theorem residue_neg {x : F} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  have h' : ‖-x‖ ≤ 1 := by rw [norm_neg]; exact hx
  rw [residue_eq_residue_valuationSubring hx, residue_eq_residue_valuationSubring h', ← map_neg]; rfl

theorem residue_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, residue_add hx (by rw [norm_neg]; exact hy), residue_neg hy, ← sub_eq_add_neg]

theorem residue_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih,
      pow_succ]

theorem residue_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self a s))
        (norm_sum_le_of_forall_norm_le s f zero_le_one fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem exists_norm_le_one_residue_eq (a : Desingularization.NonarchimedeanAnalysis.NormResidueField F) : ∃ x : F, ‖x‖ ≤ 1 ∧ residue x = a := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨x, mem_valuationSubring_iff_norm_le_one.1 hx, residue_eq_residue_valuationSubring (mem_valuationSubring_iff_norm_le_one.1 hx)⟩

end

section
variable {P E : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [Algebra P E] (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖)

noncomputable def valuationSubringMap : (NormedField.valuation (K := P)).valuationSubring →+*
    (NormedField.valuation (K := E)).valuationSubring where
  toFun a := ⟨algebraMap P E a, mem_valuationSubring_iff_norm_le_one.2 (by rw [hE]; exact mem_valuationSubring_iff_norm_le_one.1 a.2)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem isLocalHom_valuationSubringMap : IsLocalHom (valuationSubringMap hE) := by
  constructor
  intro a ha
  rw [isUnit_valuationSubring_iff_norm_eq_one] at ha ⊢
  have : ((valuationSubringMap hE a : _) : E) = algebraMap P E a := rfl
  rw [this, hE] at ha; exact ha

noncomputable def residueFieldMap : Desingularization.NonarchimedeanAnalysis.NormResidueField P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (valuationSubringMap hE) (isLocalHom_valuationSubringMap hE)

theorem residueFieldMap_residue {c : P} (hc : ‖c‖ ≤ 1) : residueFieldMap hE (residue c) = residue (algebraMap P E c) := by
  have hc' : ‖algebraMap P E c‖ ≤ 1 := by rw [hE]; exact hc
  haveI := isLocalHom_valuationSubringMap hE
  rw [residue_eq_residue_valuationSubring hc, residue_eq_residue_valuationSubring hc']
  exact IsLocalRing.ResidueField.map_residue (valuationSubringMap hE) _

theorem residue_algebraMap_mul {c : P} {x : E} (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    residue (algebraMap P E c * x) = residueFieldMap hE (residue c) * residue x := by
  rw [residue_mul (by rw [hE]; exact hc) hx, residueFieldMap_residue hE hc]

end

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem isAlgClosed_normResidueField [IsAlgClosed F] : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField F) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun q hq hirr => ?_
  choose lf hlf1 hlf2 using (exists_norm_le_one_residue_eq (F := F))
  set n := q.natDegree with hn_def
  have hn : 0 < n := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  set g : Polynomial F := ∑ i : Fin n, Polynomial.C (lf (q.coeff i)) * Polynomial.X ^ (i : ℕ)
    with hg_def
  have hg : g.degree < n := Polynomial.degree_sum_fin_lt _
  have hdeg : (Polynomial.X ^ n + g).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  have hd0 : (Polynomial.X ^ n + g).degree ≠ 0 := by
    rw [hdeg]; exact_mod_cast hn.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n + g) hd0
  have hev : α ^ n + ∑ i : Fin n, lf (q.coeff i) * α ^ (i : ℕ) = 0 := by
    have := hα.eq_zero
    simpa [g, Polynomial.eval_finsetSum] using this
  have hα1 : ‖α‖ ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have hS : ‖∑ i : Fin n, lf (q.coeff i) * α ^ (i : ℕ)‖ ≤ ‖α‖ ^ (n - 1) := by
      refine norm_sum_le_of_forall_norm_le _ _ (pow_nonneg (norm_nonneg _) _) fun i _ => ?_
      rw [norm_mul, norm_pow]
      calc ‖lf (q.coeff i)‖ * ‖α‖ ^ (i : ℕ) ≤ 1 * ‖α‖ ^ (n - 1) :=
            mul_le_mul (hlf1 _) (pow_le_pow_right₀ hlt.le (by omega)) (by positivity) zero_le_one
        _ = _ := one_mul _
    have hlt2 : ‖α‖ ^ (n - 1) < ‖α‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
    have heq : α ^ n = -∑ i : Fin n, lf (q.coeff i) * α ^ (i : ℕ) := eq_neg_of_add_eq_zero_left hev
    have : ‖α ^ n‖ = ‖∑ i : Fin n, lf (q.coeff i) * α ^ (i : ℕ)‖ := by rw [heq, norm_neg]
    rw [norm_pow] at this
    linarith
  have hterm : ∀ i : Fin n, ‖lf (q.coeff i) * α ^ (i : ℕ)‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hlf1 _) (by positivity) (pow_le_one₀ (norm_nonneg _) hα1)
  have hS1 : ‖∑ i : Fin n, lf (q.coeff i) * α ^ (i : ℕ)‖ ≤ 1 :=
    norm_sum_le_of_forall_norm_le _ _ zero_le_one fun i _ => hterm i
  refine ⟨residue α, ?_⟩
  have h0 := congrArg residue hev
  rw [residue_add (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα1) hS1, residue_pow hα1,
    residue_sum _ _ (fun i _ => hterm i), residue_zero] at h0
  have hsum : ∑ i : Fin n, residue (lf (q.coeff i) * α ^ (i : ℕ)) =
      ∑ i : Fin n, q.coeff i * residue α ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i _ => by
      rw [residue_mul (hlf1 _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα1), residue_pow hα1,
        hlf2]
  rw [hsum] at h0
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Finset.sum_range
    (fun i => q.coeff i * residue α ^ i), ← hn_def, hq.coeff_natDegree, one_mul, add_comm]
  exact h0

end

end Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm
