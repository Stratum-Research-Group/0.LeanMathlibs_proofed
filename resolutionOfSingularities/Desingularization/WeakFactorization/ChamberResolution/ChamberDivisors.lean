import Desingularization.WeakFactorization.ChamberResolution.ResolutionConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mem_radical_cd {R : Subalgebra k K} {X : Set K} {f : K} :
    f ∈ _root_.Desingularization.LogRegularModels.radical R X ↔ f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R X :=
  Iff.rfl

private theorem radical_eq_map_cd (R : Subalgebra k K) (X : Set K) :
    _root_.Desingularization.LogRegularModels.radical R X =
      ((Submodule.map (Algebra.linearMap R K)
        (Ideal.radical (Submodule.comap (Algebra.linearMap R K) (Submodule.span R X))) : Submodule R K) : Set K) := by
  ext f
  rw [mem_radical_cd, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨hf, n, hn⟩
    refine ⟨⟨f, hf⟩, ?_, rfl⟩
    show ∃ n : ℕ, (⟨f, hf⟩ : R) ^ n ∈ Submodule.comap (Algebra.linearMap R K) (Submodule.span R X)
    exact ⟨n, hn⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, r ^ n ∈ Submodule.comap (Algebra.linearMap R K) (Submodule.span R X) := hr
    exact ⟨r.2, n, hn⟩

private theorem spanIn_radical_cd (R : Subalgebra k K) (X : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.radical R X) = _root_.Desingularization.LogRegularModels.radical R X := by
  rw [radical_eq_map_cd R X]
  exact congrArg SetLike.coe (Submodule.span_eq _)

private theorem radical_radical_cd (R : Subalgebra k K) (X : Set K) :
    _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.radical R X) = _root_.Desingularization.LogRegularModels.radical R X := by
  apply Set.Subset.antisymm
  · intro f hf
    rw [mem_radical_cd] at hf ⊢
    obtain ⟨hfR, n, hn⟩ := hf
    rw [spanIn_radical_cd, mem_radical_cd] at hn
    obtain ⟨-, m, hm⟩ := hn
    exact ⟨hfR, n * m, by rw [pow_mul]; exact hm⟩
  · intro f hf
    have hf' := hf
    rw [mem_radical_cd] at hf' ⊢
    refine ⟨hf'.1, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span hf

theorem radical_radical {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.radical R X) = _root_.Desingularization.LogRegularModels.radical R X := by
  exact radical_radical_cd R X

theorem snc_congr_radical {R : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R) (h : _root_.Desingularization.LogRegularModels.radical R (D R) = _root_.Desingularization.LogRegularModels.radical R (D' R)) :
    _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D' R := by
  unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hs ⊢
  obtain ⟨C, hC⟩ := hs
  obtain ⟨a₀, ha₀, hn, hr⟩ := C.bdry
  exact ⟨{ C with bdry := ⟨a₀, ha₀, hn, h.symm.trans hr⟩ }, hC⟩

theorem isOpenIn_self [Desingularization.PerfectBaseField k] {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) : _root_.Desingularization.LogRegularModels.IsOpenSubspace X X := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hX
  unfold _root_.Desingularization.LogRegularModels.IsOpenSubspace
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hXs, Set.mem_iUnion₂] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hXs]
  exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA

theorem exists_monomial_generators [Desingularization.PerfectBaseField k] (hMT : MonomialsAreToric.{u}) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {m π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hm : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X m) {R : Subalgebra k K} (hR : R ∈ X) (hmono : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π m R) {Ch : ToricChart k K}
    (T : ToricPoint Ch R π) (hs : Ch.IsSmoothAt Ch.center) :
    ∃ S : Set (Fin Ch.dim → ℤ), S.Finite ∧ S.Nonempty ∧ S ⊆ T.faceMonoid ∧ m R = _root_.Desingularization.LogRegularModels.spanIn R (Ch.monomial '' S) := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  obtain ⟨A, hA, hRA, hAX⟩ := (isOpenIn_self hX).2 R hR
  obtain ⟨S0, hS0fin, -, ⟨f0, hf0S, hf0⟩, hS0⟩ := hm A hA hAX
  have hmR : m R = _root_.Desingularization.LogRegularModels.spanIn R S0 := hS0 R hRA
  have hmono' : m R = _root_.Desingularization.LogRegularModels.spanIn R (m R ∩ _root_.Desingularization.LogRegularModels.monomials π R) := hmono
  have hfin : ∀ s ∈ S0, ∃ T : Finset K, (↑T : Set K) ⊆ m R ∩ _root_.Desingularization.LogRegularModels.monomials π R ∧
      s ∈ Submodule.span R (↑T : Set K) := by
    intro s hs
    have hsm : s ∈ m R := by rw [hmR]; exact Submodule.subset_span hs
    rw [hmono'] at hsm
    exact Submodule.mem_span_finite_of_mem_span hsm
  choose! Tf hTsub hTmem using hfin
  set F : Set K := ⋃ s ∈ S0, (↑(Tf s) : Set K) with hFdef
  have hFfin : F.Finite := hS0fin.biUnion (fun s _ => (Tf s).finite_toSet)
  have hFm : F ⊆ m R ∩ _root_.Desingularization.LogRegularModels.monomials π R := by
    intro f hf
    rw [hFdef, Set.mem_iUnion₂] at hf
    obtain ⟨s, hs, hfs⟩ := hf
    exact hTsub s hs hfs
  have hS0F : S0 ⊆ _root_.Desingularization.LogRegularModels.spanIn R F := by
    intro s hs
    exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := fun s => (↑(Tf s) : Set K)) hs) (hTmem s hs)
  have hspanF : _root_.Desingularization.LogRegularModels.spanIn R F = m R := by
    apply Set.Subset.antisymm
    · rw [hmono']
      exact Submodule.span_mono hFm
    · rw [hmR]
      exact Submodule.span_le.mpr hS0F
  have hq : ∀ f ∈ F, ∃ q ∈ T.faceMonoid, _root_.Desingularization.LogRegularModels.IsUnitIn R (f / Ch.monomial q) :=
    fun f hf => hMT Ch R π T hs f (hFm hf).2
  choose! qf hqT hqU using hq
  have hmon_ne : ∀ q, Ch.monomial q ≠ 0 := fun q => Units.ne_zero _
  have hFne : F.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hF
    have h0 : f0 ∈ _root_.Desingularization.LogRegularModels.spanIn R F := by rw [hspanF, hmR]; exact Submodule.subset_span hf0S
    rw [hF] at h0
    have h0' : f0 ∈ (Submodule.span R (∅ : Set K) : Submodule R K) := h0
    rw [Submodule.span_empty, Submodule.mem_bot] at h0'
    exact hf0 h0'
  refine ⟨qf '' F, hFfin.image _, hFne.image _, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hqT f hf
  · rw [← hspanF]
    show ((Submodule.span R F : Submodule R K) : Set K) =
      ((Submodule.span R (Ch.monomial '' (qf '' F)) : Submodule R K) : Set K)
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      obtain ⟨hu1, -, -⟩ := hqU f hf
      have e : (⟨f / Ch.monomial (qf f), hu1⟩ : R) • Ch.monomial (qf f) = f := by
        rw [Subalgebra.smul_def]
        exact div_mul_cancel₀ f (hmon_ne _)
      rw [SetLike.mem_coe, ← e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨qf f, ⟨f, hf, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨-, hu2, hu3⟩ := hqU f hf
      have hf0' : f ≠ 0 := by
        intro h
        rw [h, zero_div] at hu2
        exact hu2 rfl
      have e : (⟨(f / Ch.monomial (qf f))⁻¹, hu3⟩ : R) • f = Ch.monomial (qf f) := by
        rw [Subalgebra.smul_def]
        show (f / Ch.monomial (qf f))⁻¹ * f = Ch.monomial (qf f)
        rw [inv_div, div_mul_cancel₀ _ hf0']
      rw [SetLike.mem_coe, ← e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hf)

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

noncomputable def chamberDivisorIdeal (F : GradedExtension k K L) (C : Chamber F) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R => _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R)

variable {F : GradedExtension k K L} {C : Chamber F}

theorem exists_toricPoint_of_isResolution (hT : ExistsToricPointOnBlowup.{u}) (hTN : ToricPointLiftsToBlowup.{u}) (hMT : MonomialsAreToric.{u}) (hDw : WallDivisorIdealIsIdeal.{u})
    (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k] {V : _root_.Desingularization.LogRegularModels.Model k K} {m : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hres : IsResolution F C V m) {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I}
    (hadj : Wd.minus = C ∨ Wd.plus = C) {R R0 : Subalgebra k K} (hR : R ∈ V) (hR0 : R0 ∈ Wd.space)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) {Ch : ToricChart k K} (hCh : Ch.IsChartAt F Wd R0) :
    ∃ R1 ∈ C.space, _root_.Desingularization.LogRegularModels.Dominates R R1 ∧ _root_.Desingularization.LogRegularModels.Dominates R1 R0 ∧ ∃ Inv : Finset (Fin Ch.dim), IsChamberChartPoint F C Ch R1 Inv ∧
      (∀ s : ℤ, (s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) →
        (∃ κ ∈ Ch.exponentCone, -κ ∈ Ch.invertedCone Inv ∧ Ch.weight κ = s * Wd.weightBound) ∧
        ∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ j0 ∈ Inv ∧ 0 < s * Ch.coordWeight j0) ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) ∧
      ((1 : K) ∈ chamberBoundaryIdeal F C R1 → ∀ S : Finset ℤ, ∑ l ∈ S, l = 0 → (1 : K) ∈ idealProduct (weightIdeal F C.charts) S R1) ∧
      ∃ T : ToricPoint Ch R (chamberDivisorIdeal F C), ∀ j ∈ T.freeCoords, j ∉ Inv := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  have hRV : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (chamberModel F C (chamberPeriod F C)) m := by
    rw [← hres.eq_blowup]; exact hR
  obtain ⟨hRloc, R', hR', hRR'⟩ := _root_.Desingularization.WeakFactorization.WeightedModels.isLocal_and_dominates_of_mem_normalized_blowup hRV
  obtain ⟨hR'loc, R1, hR1, hR'R1⟩ :=
    _root_.Desingularization.WeakFactorization.WeightedModels.isLocal_and_dominates_of_mem_normalized_blowup (W := C.space)
      (J := idealProduct (weightIdeal F C.charts) ((Finset.Ioo (-((chamberPeriod F C : ℕ) : ℤ)) (chamberPeriod F C : ℤ)).erase 0)) hR'
  have hRR1 : _root_.Desingularization.LogRegularModels.Dominates R R1 := dominates_trans hRR' hR'R1
  obtain ⟨R0', hR0', hR1R0'⟩ := below hadj hR1
  have hR0eq : R0' = R0 :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorCoeffSpans.eq_of_dominates_of_mem_variety (_root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      Wd.isVariety_space hR0' hR0 hRloc (dominates_trans hRR1 hR1R0') hd
  subst hR0eq
  have hCh' := hCh
  unfold ToricChart.IsChartAt at hCh'
  obtain ⟨hcen, -, -, -, hsm⟩ := hCh'
  have hs : Ch.IsSmoothAt Ch.center := by rw [hcen]; exact hsm
  obtain ⟨Inv, hICC, hsc, hbd, -⟩ := exists_chamberPoint hCC hadj hR1 hR0 hR1R0' hCh
  obtain ⟨Tπ, hTπ⟩ := exists_toricPoint_of_mem_chamberModel hT (isIdeal_gradedProduct hCE hCC hadj) hR' hR1 hR'R1 hR0 hCh hICC
  have hXvar := (isVariety_chamberModel hCE hCC hadj).1
  have hJcoh := isIdeal_chamberIdeal hDw hCE hCC hadj
  have hJsub : chamberIdeal F C R1 ⊆ ↑R1 :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.subset_of_isIdealSheaf (isOpenIn_self C.isVariety_space) hJcoh hR1
  have hπR' : _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R' = _root_.Desingularization.LogRegularModels.spanIn R' (chamberIdeal F C R1) :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates (_root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      C.isVariety_space hR1 hR'loc hR'R1 _
  have hπR : _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R = _root_.Desingularization.LogRegularModels.spanIn R (chamberIdeal F C R1) :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates (_root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
      C.isVariety_space hR1 hRloc hRR1 _
  have hDsub : _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R' ⊆ ↑R' := by
    rw [hπR']
    exact _root_.Desingularization.WeakFactorization.WeightedModels.spanIn_subset (hJsub.trans (SetLike.coe_subset_coe.mpr hR'R1.1))
  have hgen := exists_monomial_generators hMT hXvar hres.is_ideal hR' (hres.monomial_ideal R' hR') Tπ hs
  have hRbl : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R'} m :=
    _root_.Desingularization.WeakFactorization.WeightedModels.mem_normalized_blowup_of_dominates (J' := m) hXvar hRV hR' hRR' rfl
  obtain ⟨T', -, hback, -⟩ := hTN Ch R' (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) m Tπ R hs hDsub hgen hRbl
  have hpb : _root_.Desingularization.LogRegularModels.pullback {R'} (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) R =
      _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R := by
    have hset : {f | ∃ R'' ∈ ({R'} : Set (Subalgebra k K)), _root_.Desingularization.LogRegularModels.Dominates R R'' ∧
        f ∈ _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R''} = _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R' := by
      ext f
      constructor
      · rintro ⟨R'', hR'', -, hf⟩
        rw [Set.mem_singleton_iff] at hR''
        subst hR''
        exact hf
      · intro hf
        exact ⟨R', Set.mem_singleton _, hRR', hf⟩
    show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ R'' ∈ ({R'} : Set (Subalgebra k K)), _root_.Desingularization.LogRegularModels.Dominates R R'' ∧
        f ∈ _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R''} = _
    rw [hset, hπR', hπR]
    exact _root_.Desingularization.WeakFactorization.WeightedModels.spanIn_spanIn_of_le hRR'.1 _
  have hrad : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback {R'} (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) R) =
      _root_.Desingularization.LogRegularModels.radical R (chamberDivisorIdeal F C R) := by
    rw [hpb]
    exact (radical_radical_cd R _).symm
  exact ⟨R1, hR1, hRR1, hR1R0', Inv, hICC, hsc, hbd, _root_.Desingularization.WeakFactorization.WeightedModels.toricPointOfRadicalEq T' hrad,
    fun j hj => hTπ j (hback j hj).1⟩

end

end Desingularization.WeakFactorization.ChamberResolution
