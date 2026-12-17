import Desingularization.SemistableReduction.SeriesFamilies.DominationSpanIn
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isIntegral_of_le (hB : SubalgebraSpectrumProperties k) {X Y : Subalgebra k K} (h : X ≤ Y) {x : K} (hx : IsIntegral X x) :
    IsIntegral Y x := by
  rw [hB.normal_val] at hx ⊢
  exact fun O hO hYO => hx O hO (h.trans hYO)

lemma normalize_le_of_isNormal (hB : SubalgebraSpectrumProperties k) {X L : Subalgebra k K} (hL : IsNormal L) (h : X ≤ L) :
    Desingularization.LogRegularModels.normalization X ≤ L := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact hL x (isIntegral_of_le hB h hx)

lemma normalize_mono (hB : SubalgebraSpectrumProperties k) {X Y : Subalgebra k K} (h : X ≤ Y) :
    Desingularization.LogRegularModels.normalization X ≤ Desingularization.LogRegularModels.normalization Y := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_of_le hB h hx)

lemma isNormal_normalize (hB : SubalgebraSpectrumProperties k) (X : Subalgebra k K) : IsNormal (Desingularization.LogRegularModels.normalization X) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral X x
  rw [hB.normal_val] at hx ⊢
  intro O hO hXO
  apply hx O hO
  refine Algebra.adjoin_le ?_
  intro y hy
  have hy' : IsIntegral X y := hy
  rw [hB.normal_val] at hy'
  exact hy' O hO hXO

lemma normalize_eq_self_of_isNormal (hB : SubalgebraSpectrumProperties k) {C : Subalgebra k K} (hC : IsNormal C) : Desingularization.LogRegularModels.normalization C = C :=
  le_antisymm (normalize_le_of_isNormal hB hC le_rfl) (le_normalize C)

lemma isUnit_of_dominates {R' L : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates R' L) {b : K} (hb : b ∈ L) (hu : Desingularization.LogRegularModels.IsUnitIn R' b) :
    Desingularization.LogRegularModels.IsUnitIn L b := by
  by_contra hn
  exact (hd.2 ⟨hb, hn⟩).2 hu

lemma le_of_mem_spec_of_dominates (hB : SubalgebraSpectrumProperties k) {A R R' L : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hAL : A ≤ L)
    (hd : Desingularization.LogRegularModels.Dominates R' L) (hRR' : R ≤ R') : R ≤ L := by
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.mp hR
  intro x hx
  obtain ⟨a, ha, b, hb, hU, rfl⟩ := hfr x hx
  have hU' : Desingularization.LogRegularModels.IsUnitIn R' b := ⟨hRR' hU.1, hU.2.1, hRR' hU.2.2⟩
  have hUL := isUnit_of_dominates hd (hAL hb) hU'
  rw [div_eq_mul_inv]
  exact L.mul_mem (hAL ha) hUL.2.2

lemma mem_of_pow_mem {L : Subalgebra k K} (hL : IsNormal L) {x : K} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ L) : x ∈ L := by
  apply hL
  have hI : IsIntegral L (x ^ n) := isIntegral_algebraMap (R := L) (A := K) (x := ⟨_, h⟩)
  exact IsIntegral.of_pow hn hI

end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
