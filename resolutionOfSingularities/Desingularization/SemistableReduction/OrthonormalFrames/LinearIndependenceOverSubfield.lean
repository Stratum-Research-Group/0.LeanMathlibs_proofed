import Desingularization.SemistableReduction.OrthonormalFrames.MemTateAlgebraBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

open Polynomial

section
variable {E : Type u} [Field E]

def LinearIndependentOverSubfield (L : Subfield E) {r : ℕ} (f : Fin r → E) : Prop :=
  ∀ a : Fin r → E, (∀ i, a i ∈ L) → ∑ i, a i * f i = 0 → ∀ i, a i = 0

variable {L0 Kc : Subfield E}

lemma exists_nontrivial_relation_in_subfield (hLK : L0 ≤ Kc) {r : ℕ} {β : Type*} [Fintype β] (c : Fin r → β → E)
    (hc : ∀ i b, c i b ∈ L0) (k : Fin r → E) (hk : ∀ i, k i ∈ Kc) (hk0 : ∃ i, k i ≠ 0)
    (hrel : ∀ b, ∑ i, k i * c i b = 0) :
    ∃ a : Fin r → E, (∀ i, a i ∈ L0) ∧ (∃ i, a i ≠ 0) ∧ ∀ b, ∑ i, a i * c i b = 0 := by
  classical
  let V : Submodule L0 E :=
    { carrier := Kc
      add_mem' := Kc.add_mem
      zero_mem' := Kc.zero_mem
      smul_mem' := fun l x hx => by
        rw [Subfield.smul_def, smul_eq_mul]; exact Kc.mul_mem (hLK l.2) hx }
  obtain ⟨i0, hi0⟩ := hk0
  have hv : (⟨k i0, hk i0⟩ : V) ≠ 0 := fun h => hi0 (congrArg Subtype.val h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L0 V, ψ ⟨k i0, hk i0⟩ ≠ 0 := by
    by_contra hcon; push Not at hcon
    letI : Module.Free L0 V := Module.Free.of_divisionRing (K := L0) (V := V)
    letI : Module.Projective L0 V := Module.Projective.of_free
    exact hv ((Module.forall_dual_apply_eq_zero_iff L0 _).1 hcon)
  refine ⟨fun i => (ψ ⟨k i, hk i⟩ : E), fun i => (ψ _).2, ⟨i0, fun h => hψ (Subtype.ext h)⟩,
    fun b => ?_⟩
  have h1 : (∑ i, (⟨c i b, hc i b⟩ : L0) • (⟨k i, hk i⟩ : V)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Subfield.smul_def, smul_eq_mul, Submodule.coe_zero]
    rw [← hrel b]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := congrArg ψ h1
  rw [map_sum, map_zero] at h2
  simp only [map_smul, smul_eq_mul] at h2
  have h3 : ∑ i, c i b * (ψ ⟨k i, hk i⟩ : E) = 0 := by
    have := congrArg (L0.subtype) h2
    rw [map_sum, map_zero] at this
    simpa using this
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma linearIndependentOverSubfield_of_coeffs_mem (hLK : L0 ≤ Kc) {n r : ℕ} (φ : Fin n → E) (hφ : LinearIndependentOverSubfield Kc φ) (f : Fin r → E)
    (l : Fin r → Fin n → E) (hl : ∀ i b, l i b ∈ L0) (hf : ∀ i, f i = ∑ b, l i b * φ b)
    (hfL : LinearIndependentOverSubfield L0 f) : LinearIndependentOverSubfield Kc f := by
  classical
  intro k hk hrel
  by_contra hne
  push Not at hne
  have hexp : ∀ a : Fin r → E, ∑ i, a i * f i = ∑ b, (∑ i, a i * l i b) * φ b := fun a => by
    simp only [hf, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  have hz : ∀ b, ∑ i, k i * l i b = 0 := by
    refine hφ (fun b => ∑ i, k i * l i b)
      (fun b => Kc.sum_mem fun i _ => Kc.mul_mem (hk i) (hLK (hl i b))) ?_
    rw [← hexp]; exact hrel
  obtain ⟨a, ha, ⟨i0, hi0⟩, hza⟩ := exists_nontrivial_relation_in_subfield hLK l hl k hk hne hz
  have := hfL a ha (by rw [hexp]; simp [hza]) i0
  exact hi0 this

lemma linearIndependentOverSubfield_pow_of_minpoly_coeff_mem (a : E) (hmin : ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0) (n : ℕ)
    (hL : LinearIndependentOverSubfield L0 fun j : Fin n => a ^ (j : ℕ)) : LinearIndependentOverSubfield Kc fun j : Fin n => a ^ (j : ℕ) := by
  classical
  intro g hg hrel
  by_contra hne
  push Not at hne
  obtain ⟨j0, hj0⟩ := hne
  let Q : Kc[X] := ∑ j : Fin n, monomial (j : ℕ) (⟨g j, hg j⟩ : Kc)
  have hQc : ∀ j : Fin n, Q.coeff j = ⟨g j, hg j⟩ := fun j => by
    simp only [Q, finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [Polynomial.coeff_monomial_apply, if_neg]; exact fun h => hb (Fin.ext h)
    · simp
  have hQ0 : Q ≠ 0 := by
    intro h; have := hQc j0; rw [h, Polynomial.coeff_zero] at this
    exact hj0 (congrArg Subtype.val this).symm
  have hQa : aeval a Q = 0 := by
    simp only [Q, map_sum, aeval_monomial]
    rw [← hrel]
    exact Finset.sum_congr rfl fun j _ => rfl
  have halg : IsAlgebraic Kc a := ⟨Q, hQ0, hQa⟩
  have hint : IsIntegral Kc a := IsAlgebraic.isIntegral halg
  have hQdeg : Q.natDegree < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd j0.2 (Nat.not_lt_zero _)
    · have : Q.natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (natDegree_monomial_le _).trans (by have := j.2; omega)
      omega
  have hdeg : (minpoly Kc a).natDegree < n := by
    have := minpoly.degree_le_of_ne_zero Kc a hQ0 hQa
    have h2 := natDegree_le_natDegree (p := minpoly Kc a) (q := Q) this
    omega
  set D := (minpoly Kc a).natDegree
  have hsum : ∑ j : Fin n, ((minpoly Kc a).coeff j : E) * a ^ (j : ℕ) = 0 := by
    have h1 := aeval_eq_sum_range' hdeg a (p := minpoly Kc a)
    rw [minpoly.aeval] at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => ((minpoly Kc a).coeff j : E) * a ^ j), h1]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  have := hL (fun j => ((minpoly Kc a).coeff j : E)) (fun j => hmin j) hsum ⟨D, hdeg⟩
  simp only at this
  rw [(minpoly.monic hint).coeff_natDegree] at this
  simp at this

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
