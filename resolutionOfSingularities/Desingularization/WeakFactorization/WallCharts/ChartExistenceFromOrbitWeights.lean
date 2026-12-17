import Desingularization.WeakFactorization.WallCharts.OrbitCoordinates.RadicalOfDivisor
import Desingularization.WeakFactorization.WallCharts.OrbitPointsWithPrime
import Desingularization.WeakFactorization.WallCharts.OrbitBoundProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts.OrbitCoordinates
universe u

theorem orbit_weight_residue {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}
    (o : OrbitPoint F Wd R0) (lam : ℤ) (we : Fin o.logCoords.r → ℤ) (wy : Fin o.logCoords.c → ℤ) (j : Fin (generatorCount o lam wy))
    (hj : (j : ℕ) < o.logCoords.r + twistedCount o lam wy) :
    (∃ i, generatorWeight o lam we wy j = we i % lam) ∨ ∃ j', generatorWeight o lam we wy j = wy j' % lam := by
  obtain ⟨m, rfl⟩ : ∃ m : Fin (o.logCoords.r + twistedCount o lam wy), j = Fin.castAdd (parameterCount lam) m :=
    ⟨⟨j, hj⟩, Fin.ext rfl⟩
  induction m using Fin.addCases with
  | left i =>
    left
    exact ⟨i, by simp [generatorWeight]⟩
  | right t =>
    right
    exact ⟨(twistedIndexEquiv o lam wy t).1, by simp [generatorWeight]⟩

private theorem gradingElement_ne_zero_aux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

private theorem trdeg_eq_add_one_of_adjoin_aux {k L : Type u} [Field k] [Field L] [Algebra k L]
    (A : IntermediateField k L) (μ : L) (hμ : Transcendental A μ)
    (htop : ∀ z : L, z ∈ IntermediateField.adjoin A {μ}) :
    Algebra.trdeg k L = Algebra.trdeg k A + 1 := by
  have hrange : Set.range (fun _ : PUnit.{u+1} => μ) = {μ} := Set.range_const
  have hind : AlgebraicIndependent A (fun _ : PUnit.{u+1} => μ) := algebraicIndependent_unique_type_iff.mpr hμ
  have hbasis : IsTranscendenceBasis A (fun _ : PUnit.{u+1} => μ) := by
    refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun z => ?_⟩
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ↥A) (α := μ) z).mp (htop z)
    have hr : Polynomial.aeval μ r ∈ Algebra.adjoin A (Set.range fun _ : PUnit.{u+1} => μ) := by
      rw [hrange]; exact Polynomial.aeval_mem_adjoin_singleton _ _
    have hs : Polynomial.aeval μ s ∈ Algebra.adjoin A (Set.range fun _ : PUnit.{u+1} => μ) := by
      rw [hrange]; exact Polynomial.aeval_mem_adjoin_singleton _ _
    rw [hrs, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (⟨_, hr⟩ : Algebra.adjoin A (Set.range fun _ : PUnit.{u+1} => μ))).mul
      (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨_, hs⟩ : Algebra.adjoin A (Set.range fun _ : PUnit.{u+1} => μ))))
  have h3 : Algebra.trdeg A L = 1 := by
    rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one]
  rw [← h3]
  exact (trdeg_add_eq k A (A := L)).symm

private theorem trdeg_eq_trdeg_add_one_aux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) : Algebra.trdeg k L = Algebra.trdeg k K + 1 := by
  have h1 : Algebra.trdeg k K = Algebra.trdeg k F.embedding.fieldRange :=
    (AlgEquiv.ofInjectiveField F.embedding).trdeg_eq
  have hle : IntermediateField.adjoin k (Set.range F.embedding ∪ {F.gradingElement}) ≤
      (IntermediateField.adjoin F.embedding.fieldRange {F.gradingElement}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with ⟨x, rfl⟩ | hw
    · exact (IntermediateField.mem_restrictScalars k).mpr
        ((IntermediateField.adjoin F.embedding.fieldRange {F.gradingElement}).algebraMap_mem
          (⟨F.embedding x, x, rfl⟩ : F.embedding.fieldRange))
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      exact (IntermediateField.mem_restrictScalars k).mpr
        (IntermediateField.mem_adjoin_simple_self F.embedding.fieldRange F.gradingElement)
  have hadj : ∀ z : L, z ∈ IntermediateField.adjoin F.embedding.fieldRange {F.gradingElement} := by
    intro z
    have hz : z ∈ IntermediateField.adjoin k (Set.range F.embedding ∪ {F.gradingElement}) := by
      rw [F.adjoin_eq_top]; trivial
    exact (IntermediateField.mem_restrictScalars k).mp (hle hz)
  rw [h1]
  exact trdeg_eq_add_one_of_adjoin_aux F.embedding.fieldRange F.gradingElement F.transcendental hadj
private theorem hasMuWeight_one_aux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) : HasMuWeight F.embedding F.gradingElement 0 1 :=
  ⟨1, by simp⟩

private theorem hasMuWeight_mul_aux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) {a b : L} {m n : ℤ} (ha : HasMuWeight F.embedding F.gradingElement m a)
    (hb : HasMuWeight F.embedding F.gradingElement n b) :
    HasMuWeight F.embedding F.gradingElement (m + n) (a * b) := by
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨h, rfl⟩ := hb
  refine ⟨g * h, ?_⟩
  rw [map_mul, zpow_add₀ (gradingElement_ne_zero_aux F)]
  ring

private theorem hasMuWeight_inv_aux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) {a : L} {m : ℤ} (ha : HasMuWeight F.embedding F.gradingElement m a) :
    HasMuWeight F.embedding F.gradingElement (-m) a⁻¹ := by
  obtain ⟨g, rfl⟩ := ha
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

private theorem exists_unitWeight_generator_aux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K} (o : OrbitPoint F Wd R0) :
    ∃ lam : ℤ, ∃ ν : L, _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra ν ∧
      HasMuWeight F.embedding F.gradingElement lam ν ∧
      ∀ (a : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra a →
        HasMuWeight F.embedding F.gradingElement w a → ∃ n : ℤ, w = n * lam := by
  let S : AddSubgroup ℤ :=
    { carrier := {w | ∃ a, _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra a ∧
        HasMuWeight F.embedding F.gradingElement w a}
      add_mem' := by
        rintro m n ⟨a, ha, hma⟩ ⟨b, hb, hnb⟩
        exact ⟨a * b, ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩,
          hasMuWeight_mul_aux F hma hnb⟩
      zero_mem' := ⟨1, ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩, hasMuWeight_one_aux F⟩
      neg_mem' := by
        rintro m ⟨a, ha, hma⟩
        exact ⟨a⁻¹, ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩, hasMuWeight_inv_aux F hma⟩ }
  obtain ⟨lam, hlam⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp S.isAddCyclic
  obtain ⟨ν, hν, hνw⟩ := lam.2
  refine ⟨lam, ν, hν, hνw, fun a w ha hw => ?_⟩
  have hwS : w ∈ S := ⟨a, ha, hw⟩
  have hmem : (⟨w, hwS⟩ : S) ∈ AddSubgroup.zmultiples lam := by rw [hlam]; exact AddSubgroup.mem_top _
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  exact ⟨n, by simpa [zsmul_eq_mul] using (congrArg Subtype.val hn).symm⟩

open Classical in
private noncomputable def replaceZeroFreeCoordsAux {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K} (o : OrbitPoint F Wd R0) (x0 : L)
    (hx0 : x0 ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra)
    (hx0h : IsMuHomogeneous F.embedding F.gradingElement x0) : OrbitPoint F Wd R0 :=
  { o with
    logCoords :=
      { o.logCoords with
        y := fun j => if o.logCoords.y j = 0 then x0 else o.logCoords.y j
        maxl := by
          rw [o.logCoords.maxl]
          unfold _root_.Desingularization.LogRegularModels.spanIn
          congr 1
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro f (hf | ⟨j, rfl⟩)
            · exact Submodule.subset_span (Or.inl hf)
            · by_cases hj : o.logCoords.y j = 0
              · rw [hj]
                exact Submodule.zero_mem _
              · have hyj : o.logCoords.y j = (fun j => if o.logCoords.y j = 0 then x0 else o.logCoords.y j) j := by
                  simp only [hj, if_false]
                rw [hyj]
                exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
          · rw [Submodule.span_le]
            rintro f (hf | ⟨j, rfl⟩)
            · exact Submodule.subset_span (Or.inl hf)
            · by_cases hj : o.logCoords.y j = 0
              · simp only [hj, if_true]
                have hx := hx0
                rw [o.logCoords.maxl] at hx
                exact hx
              · simp only [hj, if_false]
                exact Submodule.subset_span (Or.inr ⟨j, rfl⟩) }
    mem_exponentCone_iff_nonneg := o.mem_exponentCone_iff_nonneg
    isHomogeneous_monomialCoord := o.isHomogeneous_monomialCoord
    isHomogeneous_freeCoord := fun j => by
      dsimp only
      split_ifs
      · exact hx0h
      · exact o.isHomogeneous_freeCoord j }

theorem chart_existence_of (hCD : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k], OrbitChartDataIsChart k)
    (hDim : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k], OrbitCoordDimension k)
    (hBd : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k], OrbitWeightBound k) : Desingularization.WeakFactorization.NormalizedChartsExist.{u} := by
  classical
  unfold Desingularization.WeakFactorization.NormalizedChartsExist
  intro k K L _ hpf _ _ _ _ F Y I Wd
  haveI : Desingularization.PerfectBaseField k := ⟨hpf⟩
  have hb := subalgebraSpectrumProperties k
  obtain ⟨N, hN⟩ := hBd k F Wd
  refine ⟨N, fun R0 hR0 => ?_⟩
  have setup : ∀ o : OrbitPoint F Wd R0,
      (∃ p : Ideal o.chartAlgebra, p.IsPrime ∧
        (∀ a : o.chartAlgebra, a ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (a : L)) ∧
        localizationAtLargestHomogeneousIdeal F.transcendental o.chartAlgebra_invariant p = o.localAlgebra) →
      ∃ lam : ℤ, ∃ ν : L, _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra ν ∧
        HasMuWeight F.embedding F.gradingElement lam ν ∧
        (∀ (a : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra a →
          HasMuWeight F.embedding F.gradingElement w a → ∃ n : ℤ, w = n * lam) ∧
        (lam ≠ 0 → |lam| ≤ (N : ℤ)) ∧
        (∀ (d : ℕ) (W : Fin d → K), _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R0 W →
          GoodDescendsFromGenericTranslate.IsResidueSeparating R0 W →
            o.logCoords.d = d + if lam = 0 then 0 else 1) := by
    rintro o ⟨p, hp, hpu, hpl⟩
    obtain ⟨lam, ν, hν, hνw, hmult⟩ := exists_unitWeight_generator_aux o
    refine ⟨lam, ν, hν, hνw, hmult, fun hlam => ?_,
      fun d W hW hS => hDim k F Wd R0 o p hp hpu hpl lam ν hν hνw hmult d W hW hS⟩
    obtain ⟨x', w', hx', hw', hw'0, hw'N⟩ := (hN R0 o).1 ν lam hν hνw hlam
    obtain ⟨n, rfl⟩ := hmult x' w' hx' hw'
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hw'0
    calc |lam| ≤ |n| * |lam| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hn)
      _ = |n * lam| := (abs_mul n lam).symm
      _ ≤ N := hw'N
  have core : ∀ o : OrbitPoint F Wd R0, (∀ j, o.logCoords.y j ≠ 0) →
      (∃ p : Ideal o.chartAlgebra, p.IsPrime ∧
        (∀ a : o.chartAlgebra, a ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (a : L)) ∧
        localizationAtLargestHomogeneousIdeal F.transcendental o.chartAlgebra_invariant p = o.localAlgebra) →
      ∃ cd : OrbitChartData F Wd R0 o, cd.chart.IsNormalized N := by
    intro o hy0 hpd
    obtain ⟨lam, ν, hν, hνw, hmult, hlamN, hdim⟩ := setup o hpd
    choose we hwe using fun i =>
      (show ∃ l, HasMuWeight F.embedding F.gradingElement l (o.logCoords.e i : L) from o.isHomogeneous_monomialCoord i)
    choose wy hwy using fun j =>
      (show ∃ l, HasMuWeight F.embedding F.gradingElement l (o.logCoords.y j) from o.isHomogeneous_freeCoord j)
    let νu : Lˣ := Units.mk0 ν hν.2.1
    have hνu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (νu : L) := hν
    have hνuw : HasMuWeight F.embedding F.gradingElement lam (νu : L) := hνw
    have hzero : lam = 0 → ∀ (x : L) (w : ℤ), _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra x →
        HasMuWeight F.embedding F.gradingElement w x → w = 0 := by
      intro h0 x w hx hw
      obtain ⟨n, hn⟩ := hmult x w hx hw
      rw [hn, h0, mul_zero]
    have htu : twistedCount o lam wy + untwistedCount o lam wy = o.logCoords.c := by
      unfold twistedCount untwistedCount
      rw [add_comm, ← Fintype.card_sum]
      conv_rhs => rw [← Fintype.card_fin o.logCoords.c]
      exact Fintype.card_congr (Equiv.sumCompl fun j : Fin o.logCoords.c => wy j % lam = 0)
    have hw_res : ∀ j : Fin (generatorCount o lam wy), (j : ℕ) < o.logCoords.r + twistedCount o lam wy →
        ∃ x : ℤ, generatorWeight o lam we wy j = x % lam ∧ (lam = 0 → |x| ≤ (N : ℤ)) := by
      intro j hj
      rcases orbit_weight_residue o lam we wy j hj with ⟨i, hi⟩ | ⟨j', hj'⟩
      · exact ⟨we i, hi, fun h0 => ((hN R0 o).2 (hzero h0)).1 i (we i) (hwe i)⟩
      · exact ⟨wy j', hj', fun h0 => ((hN R0 o).2 (hzero h0)).2 j' (wy j') (hwy j')⟩
    have hlt : ∀ j : Fin (generatorCount o lam wy), (j : ℕ) < o.logCoords.r + twistedCount o lam wy → lam ≠ 0 →
        0 ≤ generatorWeight o lam we wy j ∧ generatorWeight o lam we wy j < |lam| := by
      intro j hj hlam
      obtain ⟨x, hx, -⟩ := hw_res j hj
      rw [hx, Int.abs_eq_natAbs]
      exact ⟨Int.emod_nonneg x hlam, Int.emod_lt x hlam⟩
    have hparam : ∀ j : Fin (generatorCount o lam wy), o.logCoords.r + twistedCount o lam wy ≤ (j : ℕ) →
        lam ≠ 0 ∧ generatorWeight o lam we wy j = lam := by
      refine forall_generatorIndex_of_cases (o := o) (lam := lam) (wy := wy)
        (P := fun j => o.logCoords.r + twistedCount o lam wy ≤ (j : ℕ) → lam ≠ 0 ∧ generatorWeight o lam we wy j = lam)
        (fun j hj => ?_) (fun j _ => ?_)
      · rw [Fin.val_castAdd] at hj
        exact absurd j.isLt (Nat.not_lt.mpr hj)
      · exact ⟨ne_zero_of_parameterIndex (lam := lam) (j := j),
          generatorWeight_parameterIndex (o := o) (lam := lam) (we := we) (wy := wy) (j := j)⟩
    refine ⟨{
      numCoords := generatorCount o lam wy
      numBoundaryCoords := o.logCoords.r
      numNonunitCoords := o.logCoords.r + twistedCount o lam wy
      numBoundaryCoords_le := Nat.le_add_right _ _
      numNonunitCoords_le := Nat.le_add_right _ _
      numCoords_le_succ := Nat.add_le_add_left (parameterCount_le_one lam) _
      weights := generatorWeight o lam we wy
      coordGenerators := generators o lam νu we wy hy0
      hasWeight_coordGenerators := hasWeight_generators (o := o) (lam := lam) (ν := νu) (we := we) (wy := wy)
        (hνw := hνuw) (hwe := hwe) (hwy := hwy) (hy0 := hy0)
      coordGenerators_mem := generators_mem (o := o) (lam := lam) (ν := νu) (we := we) (wy := wy)
        (hν := hνu) (hy0 := hy0)
      isUnitIn_coordGenerators := isUnitIn_generators_of_le (o := o) (lam := lam) (ν := νu) (we := we) (wy := wy)
        (hν := hνu) (hy0 := hy0)
      not_isUnitIn_coordGenerators := not_isUnitIn_generators_of_lt (o := o) (lam := lam) (ν := νu) (we := we)
        (wy := wy) (hb := hb) (hν := hνu) (hy0 := hy0)
      weights_ne_zero_of_le := generatorWeight_ne_zero_of_le (o := o) (lam := lam) (we := we) (wy := wy)
      exists_weight_combination_of_isUnitIn := exists_weight_combination_of_isUnitIn (o := o) (lam := lam)
        (we := we) (wy := wy) hmult
      weight_not_mem_unitWeights := fun j h1 h2 =>
        generatorWeight_not_mem_unitWeights (o := o) (lam := lam) (we := we) (wy := wy) j h1 h2
      numResidueCoords := untwistedCount o lam wy
      residueCoords := untwistedBaseCoord o lam νu wy hνuw hwy
      residueCoords_mem_nonunits := untwistedBaseCoord_mem_nonunits (o := o) (lam := lam) (ν := νu) (wy := wy)
        (hb := hb) (hν := hνu) (hνw := hνuw) (hwy := hwy)
      nonunits_eq_span := nonunits_eq_span_generators (o := o) (lam := lam) (ν := νu) (we := we) (wy := wy)
        (hν := hνu) (hy0 := hy0) (hνw := hνuw) (hwy := hwy)
      radical_divisor_eq := radical_divisor_eq_prod_generators (o := o) (lam := lam) (ν := νu) (we := we)
        (wy := wy) (hν := hνu) (hy0 := hy0)
      trdeg_add_one_eq := fun d W hW hS => by
        rw [← trdeg_eq_trdeg_add_one_aux F, o.logCoords.dim, hdim d W hW hS]
        congr 1
        unfold generatorCount parameterCount
        split_ifs <;> omega }, ?_⟩
    unfold ToricChart.IsNormalized
    refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
    · change |generatorWeight o lam we wy j| ≤ (N : ℤ)
      by_cases hj : (j : ℕ) < o.logCoords.r + twistedCount o lam wy
      · obtain ⟨x, hx, hx0⟩ := hw_res j hj
        by_cases hlam : lam = 0
        · rw [hx, hlam, Int.emod_zero]
          exact hx0 hlam
        · obtain ⟨h1, h2⟩ := hlt j hj hlam
          rw [abs_of_nonneg h1]
          exact (h2.trans_le (hlamN hlam)).le
      · obtain ⟨hlam, hw⟩ := hparam j (Nat.le_of_not_lt hj)
        rw [hw]
        exact hlamN hlam
    · exact Nat.add_le_add_left (parameterCount_le_one lam) _
    · obtain ⟨hlam, hw⟩ := hparam j hj
      change generatorWeight o lam we wy j ≠ 0 ∧ ∀ j' : Fin (generatorCount o lam wy),
        (j' : ℕ) < o.logCoords.r + twistedCount o lam wy →
          0 ≤ generatorWeight o lam we wy j' ∧ generatorWeight o lam we wy j' < |generatorWeight o lam we wy j|
      rw [hw]
      exact ⟨hlam, fun j' hj' => hlt j' hj' hlam⟩
  obtain ⟨o, hpd⟩ := exists_orbitPoint_with_prime F Wd hR0
  by_cases hA : ∃ x : L, x ≠ 0 ∧ x ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra ∧
      IsMuHomogeneous F.embedding F.gradingElement x
  · obtain ⟨x0, hx0, hx0n, hx0h⟩ := hA
    obtain ⟨cd, hcd⟩ := core (replaceZeroFreeCoordsAux o x0 hx0n hx0h) (fun j => by
      simp only [replaceZeroFreeCoordsAux]
      split_ifs with h
      · exact hx0
      · exact h) hpd
    exact ⟨cd.chart, hCD k F Wd R0 _ cd, hcd⟩
  · push Not at hA
    have hr0 : o.logCoords.r = 0 := by
      by_contra hr
      exact hA _ (Units.ne_zero _) (monomialCoord_mem_nonunits o ⟨0, Nat.pos_of_ne_zero hr⟩)
        (o.isHomogeneous_monomialCoord _)
    have hy : ∀ j, o.logCoords.y j = 0 := by
      intro j
      by_contra hj
      exact hA _ hj (freeCoord_mem_nonunits o j) (o.isHomogeneous_freeCoord j)
    obtain ⟨lam, ν, hν, hνw, hmult, hlamN, hdim⟩ := setup o hpd
    have hfilt : Finset.univ.filter (fun j : Fin (parameterCount lam) => (j : ℕ) < 0) = ∅ := by
      ext j
      simp
    have hQ1 : ∀ a : Fin o.logCoords.r → ℤ, ((∏ i, o.logCoords.e i ^ a i : Lˣ) : L) = 1 := by
      intro a
      have : IsEmpty (Fin o.logCoords.r) := by
        rw [hr0]
        infer_instance
      simp
    obtain ⟨cd, hcd⟩ : ∃ cd : OrbitChartData F Wd R0 o, cd.chart.IsNormalized N := by
      refine ⟨{
        numCoords := parameterCount lam
        numBoundaryCoords := 0
        numNonunitCoords := 0
        numBoundaryCoords_le := le_rfl
        numNonunitCoords_le := Nat.zero_le _
        numCoords_le_succ := parameterCount_le_one lam
        weights := fun _ => lam
        coordGenerators := fun _ => Units.mk0 ν hν.2.1
        hasWeight_coordGenerators := fun _ => hνw
        coordGenerators_mem := fun _ => hν.1
        isUnitIn_coordGenerators := fun _ _ => hν
        not_isUnitIn_coordGenerators := fun _ hj => absurd hj (Nat.not_lt_zero _)
        weights_ne_zero_of_le := fun j _ => ne_zero_of_parameterIndex (lam := lam) (j := j)
        exists_weight_combination_of_isUnitIn := fun x w hx hw => by
          obtain ⟨n, rfl⟩ := hmult x w hx hw
          refine ⟨fun _ => n, fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          by_cases hlam : lam = 0
          · simp [hlam]
          · rw [parameterCount_eq_one lam hlam]
            push_cast
            ring
        weight_not_mem_unitWeights := fun _ _ hj => absurd hj (Nat.not_lt_zero _)
        numResidueCoords := o.logCoords.c
        residueCoords := fun _ => 0
        residueCoords_mem_nonunits := fun _ => ⟨zero_mem _, fun h => h.2.1 rfl⟩
        nonunits_eq_span := by
          rw [o.logCoords.maxl]
          unfold _root_.Desingularization.LogRegularModels.spanIn
          congr 1
          refine (Submodule.span_eq_bot.mpr ?_).trans (Submodule.span_eq_bot.mpr ?_).symm
          · rintro f (⟨a, -, ha0, -⟩ | ⟨j, rfl⟩)
            · exact absurd (funext fun i => absurd i.isLt (by omega)) ha0
            · exact hy j
          · rintro f (⟨j, hj, -⟩ | ⟨j, rfl⟩)
            · exact absurd hj (Nat.not_lt_zero _)
            · exact map_zero _
        radical_divisor_eq := by
          obtain ⟨a₀, -, -, hrad⟩ := o.logCoords.bdry
          rw [hrad, hQ1, hfilt, Finset.prod_empty]
        trdeg_add_one_eq := fun d W hW hS => by
          rw [← trdeg_eq_trdeg_add_one_aux F, o.logCoords.dim, hdim d W hW hS, hr0]
          congr 1
          unfold parameterCount
          split_ifs <;> omega }, ?_⟩
      unfold ToricChart.IsNormalized
      refine ⟨fun j => ?_, ?_, fun j _ => ?_⟩
      · exact hlamN (ne_zero_of_parameterIndex (lam := lam) (j := j))
      · exact parameterCount_le_one lam
      · exact ⟨ne_zero_of_parameterIndex (lam := lam) (j := j), fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
    exact ⟨cd.chart, hCD k F Wd R0 o cd, hcd⟩

end Desingularization.WeakFactorization.WallCharts
