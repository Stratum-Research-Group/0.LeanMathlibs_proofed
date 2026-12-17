import Desingularization.SemistableReduction.InitialFrames.AlgebraicReduction
import Desingularization.SemistableReduction.InitialFrames.IndependentReduction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

theorem exists_fin_sum_smul_of_mem_span_range {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {f : ι → M} {x : M}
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
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem substTaylor_eq_sum_smul_of_subtowerField_combination (Z : Y.FullHull) {N : ℕ} (c : Fin N → E.Q) (hc : ∀ b, c b ∈ L.Kj) (w : Fin N → L.KK)
    (x : L.KK) (hx : (x : E.Q) = ∑ b, c b * (w b : E.Q)) :
    substTaylor Z x = ∑ b, c b • substTaylor Z (w b) := by
  have e : x = ∑ b, (⟨c b, subtowerField_le_completedField (hc b)⟩ : L.KK) * w b := by
    apply Subtype.ext; rw [hx]; simp
  rw [e, ← substTaylorRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, substTaylorRingHom_apply, substTaylorRingHom_apply, substTaylor_subtowerField Z _ (hc b), smul_eq_C_mul]

theorem sub_le_of_algebraicIndependent_reduction_substTaylor [hp : Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, MemPointSpan L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hAI : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩)))
    (hW : ∀ z, MemPointSpan L Y.S.M z → ‖z‖ ≤ 1 →
      IsAlgebraic (Algebra.adjoin (residueBaseField L) (Set.range fun l => residue (y l))) (residue z)) :
    n - j ≤ s := by
  classical
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hinj : Function.Injective (algebraMap E.Q (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)) := fun x y hxy => by
    have := congrArg constantCoeff hxy
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, constantCoeff_C,
      constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at this
  have hCS : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) p := charP_of_injective_algebraMap hinj p
  set ρ : Fin s → MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) :=
    fun l => reduction (substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩) with hρ
  set q := p ^ Y.S.a with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have : IsDomain (MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) := NoZeroDivisors.to_isDomain _
  refine Desingularization.FiniteGeneration.AlgebraicIndependenceBounds.le_of_algebraicIndependent_isAlgebraic (R := Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)
    (fun l => (X l : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) ^ q) ρ (algebraicIndependent_X_pow _ _ q hq0) (fun l => ?_)
  obtain ⟨T, e, g, hX⟩ := exists_fin_sum_smul_of_mem_span_range (Z.H.coord l)
  let g' : Fin T → Y.S.M := fun i => ⟨((g i : (⊤ : IntermediateField k K)) : K) ^ q, Y.S.pow_mem _⟩
  have hXq : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) ^ q = ∑ i, e i ^ q • Z.H.ex ⟨(g' i : K), trivial⟩ := by
    rw [hX, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← map_pow]; rfl
  obtain ⟨Nb, A, hA, hON, hnorm, B, hB, hBeq⟩ := exists_subtowerField_orthonormal_basis_span_point hv g'
  have hvbK : ∀ b, (∑ i, A b i * L.η (g' i)) ∈ L.KK := fun b =>
    sum_mem fun i _ => mul_mem (subtowerField_le_completedField (hA b i)) (Y.L_le _)
  let vk : Fin Nb → L.KK := fun b => ⟨_, hvbK b⟩
  have hθv : ∀ b, substTaylor Z (vk b) = ∑ i, A b i • Z.H.ex ⟨(g' i : K), trivial⟩ := fun b =>
    substTaylor_eq_sum_smul_expansion Z (A b) (hA b) (fun i => (g' i : K)) (vk b) rfl
  have hθg : ∀ i, Z.H.ex ⟨(g' i : K), trivial⟩ = ∑ b, B i b • substTaylor Z (vk b) := by
    intro i; rw [← substTaylor_point]; exact substTaylor_eq_sum_smul_of_subtowerField_combination Z (B i) (hB i) vk _ (hBeq i)
  let d : Fin Nb → E.Q := fun b => ∑ i, e i ^ q * B i b
  have hXd : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) ^ q = ∑ b, d b • substTaylor Z (vk b) := by
    rw [hXq]
    simp_rw [hθg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [d, Finset.sum_smul]
  have hd1 : ∀ b, ‖d b‖ ≤ 1 := by
    intro b
    have := norm_le_supN_sum_fullHull_expansion_of_orthonormal hJ Z hv g' A hA hON d b
    have heq : ∑ b, d b • ∑ i, A b i • Z.H.ex ⟨(g' i : K), trivial⟩ = (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) ^ q := by
      rw [hXd]; simp only [hθv]
    rw [heq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l) q, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X, one_pow] at this
    exact this
  have hvb1 : ∀ b, ‖((vk b : L.KK) : E.Q)‖ ≤ 1 := fun b => (hnorm b).le
  let Cd : Fin Nb → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := fun b => ⟨C (d b), fun I => by
    rw [coeff_C]; split_ifs
    · exact hd1 b
    · simp⟩
  let Vb : Fin Nb → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := fun b => ⟨substTaylor Z (vk b), isInt_substTaylor_of_norm_le_one Z _ (hvb1 b)⟩
  let Xs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := ⟨X l, fun I => by
    rw [coeff_X]; split_ifs
    · simp
    · simp⟩
  have h1 : Xs ^ q = ∑ b, Cd b * Vb b := by
    apply Subtype.ext
    simp only [Xs, Cd, Vb, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    rw [hXd]
    simp only [smul_eq_C_mul]
  have h2 := congrArg (reductionRingHom (n - j) E.Q) h1
  rw [map_pow, map_sum, reductionRingHom_apply] at h2
  have hXr : (X l : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) ^ q =
      ∑ b, C (residue (d b)) * reduction (substTaylor Z (vk b)) := by
    rw [show Xs = (⟨X l, Xs.2⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q) from rfl] at h2
    rw [show reduction ((⟨X l, Xs.2⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) = X l from reduction_X l] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, reductionRingHom_apply, reductionRingHom_apply]
    exact congrArg₂ _ (reduction_C (hd1 b)) rfl
  show IsAlgebraic _ ((X l : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) ^ q)
  rw [hXr]
  have halg_b : ∀ b, IsAlgebraic (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) (reduction (substTaylor Z (vk b))) :=
    fun b => isAlgebraic_reduction_substTaylor_of_isAlgebraic_residue Z y hyW hy hAI (vk b) (hvb1 b)
      (isAlgebraic_residue_of_isIntegral hv hW (isIntegral_adjoinPoints_sum_mul_point (A b) (hA b) g') (hvb1 b))
  have hmem : ∑ b, C (residue (d b)) * reduction (substTaylor Z (vk b)) ∈
      Subalgebra.algebraicClosure (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ))
        (MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) := by
    refine sum_mem fun b _ => mul_mem ?_ (halg_b b)
    have : (C (residue (d b)) : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) =
        algebraMap (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) _
          (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) (residue (d b))) := by
      rw [← IsScalarTower.algebraMap_apply, MvPowerSeries.algebraMap_apply]; rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  exact hmem
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
