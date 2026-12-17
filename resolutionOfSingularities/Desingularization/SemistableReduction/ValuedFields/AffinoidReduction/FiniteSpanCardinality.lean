import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AlgebraicImage
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AlgebraicityOfMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

theorem span_finite {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {f : ι → M} {x : M}
    (hx : x ∈ Submodule.span R (Set.range f)) :
    ∃ (T : ℕ) (c : Fin T → R) (g : Fin T → ι), x = ∑ i, c i • f (g i) := by
  classical
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  let e := c.support.equivFin
  refine ⟨c.support.card, fun i => c (e.symm i), fun i => e.symm i, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (Equiv.sum_comp e.symm (fun i : c.support => c i • f i)).symm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem eval_linearCombination (Z : Y.BaseHull) {N : ℕ} (c : Fin N → E.Q) (hc : ∀ b, c b ∈ L.Kj) (w : Fin N → L.KK)
    (x : L.KK) (hx : (x : E.Q) = ∑ b, c b * (w b : E.Q)) :
    theta Z x = ∑ b, c b • theta Z (w b) := by
  have e : x = ∑ b, (⟨c b, intermediateField_le_compositum (hc b)⟩ : L.KK) * w b := by
    apply Subtype.ext; rw [hx]; simp
  rw [e, ← thetaHom_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, thetaHom_apply, thetaHom_apply, theta_mem_intermediateField Z _ (hc b), smul_eq_C_mul]

theorem card_le [hp : Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, IsOfWeight L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hAI : AlgebraicIndependent (residue E.Q) (fun l => reduction (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩)))
    (hW : ∀ z, IsOfWeight L Y.S.M z → ‖z‖ ≤ 1 →
      IsAlgebraic (Algebra.adjoin (compositum L) (Set.range fun l => residuePolynomial (y l))) (residuePolynomial z)) :
    n - j ≤ s := by
  classical
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hinj : Function.Injective (algebraMap E.Q (series (n - j) E.Q)) := fun x y hxy => by
    have := congrArg constantCoeff hxy
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, constantCoeff_C,
      constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at this
  have hCS : CharP (series (n - j) E.Q) p := charP_of_injective_algebraMap hinj p
  set ρ : Fin s → MvPowerSeries (Fin (n - j)) (residue E.Q) :=
    fun l => reduction (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩) with hρ
  set q := p ^ Y.S.a with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have : IsDomain (MvPowerSeries (Fin (n - j)) (residue E.Q)) := NoZeroDivisors.to_isDomain _
  refine card_le_of_isAlgebraic (R := residue E.Q)
    (fun l => (X l : MvPowerSeries (Fin (n - j)) (residue E.Q)) ^ q) ρ (linearIndependent_reduction_X_pow _ _ q hq0) (fun l => ?_)
  obtain ⟨T, e, g, hX⟩ := span_finite (Z.H.coord l)
  let g' : Fin T → Y.S.M := fun i => ⟨((g i : (⊤ : IntermediateField k K)) : K) ^ q, Y.S.pow_mem _⟩
  have hXq : (X l : series (n - j) E.Q) ^ q = ∑ i, e i ^ q • Z.H.ex ⟨(g' i : K), trivial⟩ := by
    rw [hX, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← map_pow]; rfl
  obtain ⟨Nb, A, hA, hON, hnorm, B, hB, hBeq⟩ := exists_orthonormalBasis hv g'
  have hvbK : ∀ b, (∑ i, A b i * L.η (g' i)) ∈ L.KK := fun b =>
    sum_mem fun i _ => mul_mem (intermediateField_le_compositum (hA b i)) (Y.L_le _)
  let vk : Fin Nb → L.KK := fun b => ⟨_, hvbK b⟩
  have hθv : ∀ b, theta Z (vk b) = ∑ i, A b i • Z.H.ex ⟨(g' i : K), trivial⟩ := fun b =>
    isLinearMap_theta Z (A b) (hA b) (fun i => (g' i : K)) (vk b) rfl
  have hθg : ∀ i, Z.H.ex ⟨(g' i : K), trivial⟩ = ∑ b, B i b • theta Z (vk b) := by
    intro i; rw [← theta_eta]; exact eval_linearCombination Z (B i) (hB i) vk _ (hBeq i)
  let d : Fin Nb → E.Q := fun b => ∑ i, e i ^ q * B i b
  have hXd : (X l : series (n - j) E.Q) ^ q = ∑ b, d b • theta Z (vk b) := by
    rw [hXq]
    simp_rw [hθg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [d, Finset.sum_smul]
  have hd1 : ∀ b, ‖d b‖ ≤ 1 := by
    intro b
    have := norm_lower_bound hJ Z hv g' A hA hON d b
    have heq : ∑ b, d b • ∑ i, A b i • Z.H.ex ⟨(g' i : K), trivial⟩ = (X l : series (n - j) E.Q) ^ q := by
      rw [hXd]; simp only [hθv]
    rw [heq, SeriesComposition.supNorm_pow (SeriesComposition.hasBoundedCoeffs_X l) q, SeriesComposition.supNorm_X, one_pow] at this
    exact this
  have hvb1 : ∀ b, ‖((vk b : L.KK) : E.Q)‖ ≤ 1 := fun b => (hnorm b).le
  let Cd : Fin Nb → SeriesComposition.integralSubring (n - j) E.Q := fun b => ⟨C (d b), fun I => by
    rw [coeff_C]; split_ifs
    · exact hd1 b
    · simp⟩
  let Vb : Fin Nb → SeriesComposition.integralSubring (n - j) E.Q := fun b => ⟨theta Z (vk b), isIntegral_eval Z _ (hvb1 b)⟩
  let Xs : SeriesComposition.integralSubring (n - j) E.Q := ⟨X l, fun I => by
    rw [coeff_X]; split_ifs
    · simp
    · simp⟩
  have h1 : Xs ^ q = ∑ b, Cd b * Vb b := by
    apply Subtype.ext
    simp only [Xs, Cd, Vb, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    rw [hXd]
    simp only [smul_eq_C_mul]
  have h2 := congrArg (reductionRingHom (n - j) E.Q) h1
  rw [map_pow, map_sum, reductionHom_apply] at h2
  have hXr : (X l : MvPowerSeries (Fin (n - j)) (residue E.Q)) ^ q =
      ∑ b, C (residuePolynomial (d b)) * reduction (theta Z (vk b)) := by
    rw [show Xs = (⟨X l, Xs.2⟩ : SeriesComposition.integralSubring (n - j) E.Q) from rfl] at h2
    rw [show reduction ((⟨X l, Xs.2⟩ : SeriesComposition.integralSubring (n - j) E.Q) : series (n - j) E.Q) = X l from reduction_X l] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, reductionHom_apply, reductionHom_apply]
    exact congrArg₂ _ (reduction_C (hd1 b)) rfl
  show IsAlgebraic _ ((X l : MvPowerSeries (Fin (n - j)) (residue E.Q)) ^ q)
  rw [hXr]
  have halg_b : ∀ b, IsAlgebraic (Algebra.adjoin (residue E.Q) (Set.range ρ)) (reduction (theta Z (vk b))) :=
    fun b => isAlgebraic_map Z y hyW hy hAI (vk b) (hvb1 b)
      (isAlgebraic_of_isIntegral hv hW (isIntegral_linearCombination (A b) (hA b) g') (hvb1 b))
  have hmem : ∑ b, C (residuePolynomial (d b)) * reduction (theta Z (vk b)) ∈
      Subalgebra.algebraicClosure (Algebra.adjoin (residue E.Q) (Set.range ρ))
        (MvPowerSeries (Fin (n - j)) (residue E.Q)) := by
    refine sum_mem fun b _ => mul_mem ?_ (halg_b b)
    have : (C (residuePolynomial (d b)) : MvPowerSeries (Fin (n - j)) (residue E.Q)) =
        algebraMap (Algebra.adjoin (residue E.Q) (Set.range ρ)) _
          (algebraMap (residue E.Q) (Algebra.adjoin (residue E.Q) (Set.range ρ)) (residuePolynomial (d b))) := by
      rw [← IsScalarTower.algebraMap_apply, MvPowerSeries.algebraMap_apply]; rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  exact hmem
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
