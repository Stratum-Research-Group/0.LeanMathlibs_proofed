import Desingularization.SemistableReduction.AdditivePolynomials.ReductionSetup
import Desingularization.SemistableReduction.WeightedGaussCompletion.MatrixDistance
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisReduction

section
variable {p : ℕ}

theorem isOrthonormalPBasis_fin_zero_of_perfect {E : Type u} [NormedField E] (P : Subfield E)
    (hperf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x) (u : Fin 0 → P) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hperf x x.2
    refine ⟨fun _ => ⟨y, hy⟩, ?_⟩
    rw [Fintype.sum_unique]
    apply Subtype.ext
    simp [hyx]
  · refine ⟨?_, fun m => m.elim0⟩
    rw [Fintype.sum_unique, Subsingleton.elim J default]
    simp

theorem isOrthonormalPBasis_sumElim_fin_zero_left {E : Type u} [NormedField E] {e : ℕ} (v : Fin 0 → E) (s : Fin e → E)
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p s) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim v s) := by
  have hfun : Sum.elim v s = s ∘ Equiv.emptySum (Fin 0) (Fin e) := by
    funext x
    cases x with
    | inl a => exact a.elim0
    | inr b => rfl
  rw [hfun]
  exact SubfieldImageRadius.orthoPBasis_comp_equiv _ s h

theorem isOrthonormalPBasis_sumElim_fin_zero_right {E : Type u} [NormedField E] {j : ℕ} (s : Fin j → E) (v : Fin 0 → E)
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p s) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim s v) := by
  have hfun : Sum.elim s v = s ∘ Equiv.sumEmpty (Fin j) (Fin 0) := by
    funext x
    cases x with
    | inl a => rfl
    | inr b => exact b.elim0
  rw [hfun]
  exact SubfieldImageRadius.orthoPBasis_comp_equiv _ s h

end

section
variable {KK : Type u} [NormedField KK] [IsUltrametricDist KK] {N : Subfield KK} {O : Subring KK}
  (hO : ∀ y, y ∈ O ↔ y ∈ N ∧ ‖y‖ ≤ 1) {D : Type u} [CommRing D] [IsDomain D] {C : Subring D}
  {ρ : O →+* D} (hC : IsField C)
include hO hC

theorem reduction_mem_of_mem_sup (P L : Subfield KK)
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) (hPN : P ≤ N) (hLN : L ≤ N)
    (hR : ∀ y : O, (y : KK) ∈ Subring.closure ((P : Set KK) ∪ L) → ρ y ∈ C) :
    ∀ y : O, (y : KK) ∈ P ⊔ L → ρ y ∈ C := by
  intro y hy
  have hsup : P ⊔ L = Subfield.closure ((P : Set KK) ∪ L) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  rw [hsup, Subfield.mem_closure_iff] at hy
  obtain ⟨a, ha, b, hb, hab⟩ := hy
  have hcl : Subring.closure ((P : Set KK) ∪ L) ≤ N.toSubring := by
    rw [Subring.closure_le]
    rintro z (hz | hz)
    · exact hPN hz
    · exact hLN hz
  by_cases hb0 : b = 0
  · have h0 : (y : KK) = 0 := by rw [← hab, hb0, div_zero]
    have hy0 : y = 0 := Subtype.ext h0
    rw [hy0, map_zero]
    exact C.zero_mem
  obtain ⟨π, hπ, hπn⟩ := hon ‖b‖ (norm_nonneg _)
  have hπi : π⁻¹ ∈ Subring.closure ((P : Set KK) ∪ L) :=
    Subring.subset_closure (Or.inl (P.inv_mem hπ))
  have hb' : b * π⁻¹ ∈ Subring.closure ((P : Set KK) ∪ L) := Subring.mul_mem _ hb hπi
  have ha' : a * π⁻¹ ∈ Subring.closure ((P : Set KK) ∪ L) := Subring.mul_mem _ ha hπi
  have hbn : ‖b * π⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hπn, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0)]
  have hay : a * π⁻¹ = (y : KK) * (b * π⁻¹) := by
    rw [← hab]; field_simp
  have han : ‖a * π⁻¹‖ ≤ 1 := by
    rw [hay, norm_mul, hbn, mul_one]; exact ((hO _).1 y.2).2
  have hbi : (b * π⁻¹)⁻¹ ∈ N := N.inv_mem (hcl hb')
  have hbin : ‖(b * π⁻¹)⁻¹‖ ≤ 1 := by rw [norm_inv, hbn, inv_one]
  let bO : O := ⟨b * π⁻¹, (hO _).2 ⟨hcl hb', hbn.le⟩⟩
  let aO : O := ⟨a * π⁻¹, (hO _).2 ⟨hcl ha', han⟩⟩
  let iO : O := ⟨(b * π⁻¹)⁻¹, (hO _).2 ⟨hbi, hbin⟩⟩
  have e1 : bO * iO = 1 := by
    apply Subtype.ext
    show b * π⁻¹ * (b * π⁻¹)⁻¹ = 1
    exact mul_inv_cancel₀ (by intro h; rw [h, norm_zero] at hbn; exact zero_ne_one hbn)
  have e2 : y * bO = aO := Subtype.ext hay.symm
  have hbC : ρ bO ∈ C := hR bO hb'
  have haC : ρ aO ∈ C := hR aO ha'
  have hb1 : ρ bO * ρ iO = 1 := by rw [← map_mul, e1, map_one]
  have hbne : (⟨ρ bO, hbC⟩ : C) ≠ 0 := by
    intro h
    have h' : ρ bO = 0 := congrArg Subtype.val h
    rw [h', zero_mul] at hb1
    exact zero_ne_one hb1
  obtain ⟨w, hw⟩ := hC.mul_inv_cancel hbne
  have hw' : ρ bO * (w : D) = 1 := congrArg Subtype.val hw
  have hyw : ρ y = ρ aO * (w : D) := by
    rw [← e2, map_mul, mul_assoc, hw', mul_one]
  rw [hyw]
  exact C.mul_mem haC w.2

theorem reduction_mem_of_mem_topologicalClosure (hsmall : ∀ y : O, ‖(y : KK)‖ < 1 → ρ y = 0) (H : Subfield KK) (hHN : H ≤ N)
    (hH : ∀ y : O, (y : KK) ∈ H → ρ y ∈ C) : ∀ y : O, (y : KK) ∈ H.topologicalClosure → ρ y ∈ C := by
  intro y hy
  have hy' : (y : KK) ∈ closure (H : Set KK) := hy
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy' 1 one_pos
  have hyn := (hO _).1 y.2
  have hdz : ‖(y : KK) - z‖ < 1 := by rwa [dist_eq_norm] at hd
  have hzn : ‖z‖ ≤ 1 := by
    have e : z = (y : KK) + (z - y) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyn.2 ?_)
    rw [norm_sub_rev]; exact hdz.le
  let zO : O := ⟨z, (hO _).2 ⟨hHN hz, hzn⟩⟩
  let dO : O := ⟨y - z, (hO _).2 ⟨N.sub_mem hyn.1 (hHN hz), hdz.le⟩⟩
  have e : y = zO + dO := Subtype.ext (by show (y : KK) = z + (y - z); ring)
  rw [e, map_add, hsmall dO hdz, add_zero]
  exact hH zO hz

theorem reduction_mem_of_isAlgebraic (hint : ∀ d : D, IsIntegral C d → d ∈ C) (H : Subfield KK) (hHN : H ≤ N)
    (hH : ∀ y : O, (y : KK) ∈ H → ρ y ∈ C) (y : O) (hy : IsAlgebraic H (y : KK)) : ρ y ∈ C := by
  obtain ⟨q, hq0, hqy⟩ := hy
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image q.support
    (fun i => ‖((q.coeff i : H) : KK)‖) (Polynomial.support_nonempty.2 hq0)
  set c := q.coeff i0 with hc
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.1 hi0
  have hcK : (c : KK) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hle : ∀ i, ‖((c⁻¹ * q.coeff i : H) : KK)‖ ≤ 1 := by
    intro i
    by_cases hi : i ∈ q.support
    · have e : ((c⁻¹ * q.coeff i : H) : KK) = (c : KK)⁻¹ * (q.coeff i : KK) := by push_cast; rfl
      rw [e, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hcK), mul_one]
      exact hmax i hi
    · have e : q.coeff i = 0 := by
        by_contra h; exact hi (Polynomial.mem_support_iff.2 h)
      rw [e, mul_zero]; simp
  let k : ℕ → O := fun i => ⟨((c⁻¹ * q.coeff i : H) : KK), (hO _).2 ⟨hHN (c⁻¹ * q.coeff i).2, hle i⟩⟩
  have hk0 : k i0 = 1 := by
    apply Subtype.ext
    show ((c⁻¹ * c : H) : KK) = 1
    rw [inv_mul_cancel₀ hc0]; rfl
  have h2 : ∑ i ∈ Finset.range (q.natDegree + 1), ((q.coeff i : H) : KK) * (y : KK) ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hqy
    rw [← hqy]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hsum : ∑ i ∈ Finset.range (q.natDegree + 1), k i * y ^ i = 0 := by
    apply Subtype.ext
    have e : ((∑ i ∈ Finset.range (q.natDegree + 1), k i * y ^ i : O) : KK) =
        (c : KK)⁻¹ * ∑ i ∈ Finset.range (q.natDegree + 1), ((q.coeff i : H) : KK) * (y : KK) ^ i := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [k]; push_cast; ring
    rw [e, h2, mul_zero]; rfl
  let γ : ℕ → C := fun i => ⟨ρ (k i), hH (k i) (c⁻¹ * q.coeff i).2⟩
  let r : Polynomial C := ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (γ i)
  have hr : r.coeff i0 = 1 := by
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_eq_single i0]
    · rw [if_pos rfl]; apply Subtype.ext; show ρ (k i0) = 1; rw [hk0, map_one]
    · intro b _ hb; rw [if_neg hb]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hi0))) h
  have hr0 : r ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hr; exact zero_ne_one hr
  have hev : Polynomial.aeval (ρ y) r = 0 := by
    simp only [r, map_sum, Polynomial.aeval_monomial]
    rw [← map_zero ρ, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; rfl
  obtain ⟨w, hw⟩ := hC.mul_inv_cancel (Polynomial.leadingCoeff_ne_zero.2 hr0)
  apply hint
  refine ⟨Polynomial.C w * r, Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [mul_comm]; exact hw), ?_⟩
  rw [← Polynomial.aeval_def, map_mul, hev, mul_zero]

end

theorem sum_matrix_mul_apply_mul {KK : Type u} [Field KK] {K' : Subfield KK} {m : ℕ} (A B : Matrix (Fin m) (Fin m) K')
    (h : Fin m → KK) (a : Fin m) :
    ∑ l, (((A * B) a l : K') : KK) * h l = ∑ b, ((A a b : K') : KK) * ∑ l, ((B b l : K') : KK) * h l := by
  simp only [Matrix.mul_apply]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisReduction
