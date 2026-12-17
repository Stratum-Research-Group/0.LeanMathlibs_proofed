import Foliation.AllRanks.Global.ListedStructures.ResolutionForListsInput

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section one
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_sumIdeal_left {I J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ I R) : (1 : K) ∈ addIdeal I J R :=
  Submodule.subset_span (Set.mem_union_left _ h)
theorem one_mem_sumIdeal_right {I J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ J R) : (1 : K) ∈ addIdeal I J R :=
  Submodule.subset_span (Set.mem_union_right _ h)
theorem one_mem_mulIdeal {I J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ I R) (h' : (1 : K) ∈ J R) :
    (1 : K) ∈ mulIdeal I J R :=
  Submodule.subset_span ⟨1, h, 1, h', (one_mul 1).symm⟩
theorem one_mem_powIdeal {I : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ I R) (n : ℕ) : (1 : K) ∈ powIdeal I n R := by
  have := Submodule.pow_mem_pow (Submodule.span R (I R)) (Submodule.subset_span h : (1 : K) ∈ Submodule.span R (I R)) n
  rw [one_pow] at this
  exact this
theorem one_mem_idealListProd {R : Subalgebra k K} : ∀ (l : List (IdealSheaf k K)), (∀ I ∈ l, (1 : K) ∈ I R) → (1 : K) ∈ idealListProd l R
  | [], _ => R.one_mem
  | I :: l, h => one_mem_mulIdeal (h I (List.mem_cons.2 (Or.inl rfl))) (one_mem_idealListProd l (fun J hJ => h J (List.mem_cons.2 (Or.inr hJ))))

theorem isUnitIn_one_subalgebra (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end one

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem eq_carrier_of_one_mem {V : Model k K} (hV : IsNormalVariety V) {I : IdealSheaf k K} (hI : IsCoherentIdeal V I) {R : Subalgebra k K}
    (hR : R ∈ V) (h1 : (1 : K) ∈ I R) : I R = (R : Set K) := by
  obtain ⟨hsub, hspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV) hI hR
  apply le_antisymm hsub
  intro x hx
  rw [← hspan]
  have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem cartierQuotient_eq_spanIn_one {V : Model k K} (hV : IsNormalVariety V) {I d : IdealSheaf k K} (hI : IsCoherentIdeal V I) (hd : IsCoherentIdeal V d)
    {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ I R) (h2 : (1 : K) ∈ d R) :
    cartierQuotient V I d R = spanIn R {1} := by
  have e1 : pullback V I R = (R : Set K) := by rw [(ChartProperties.idealSheafAxioms k).pull_self hV hI hR]; exact eq_carrier_of_one_mem hV hI hR h1
  have e2 : pullback V d R = (R : Set K) := by rw [(ChartProperties.idealSheafAxioms k).pull_self hV hd hR]; exact eq_carrier_of_one_mem hV hd hR h2
  have hsR : spanIn R {(1 : K)} = (R : Set K) := spanIn_singleton_of_isUnitIn (isUnitIn_one_subalgebra R)
  have hS1 : (1 : K) ∈ {x | ∃ f g : K, f ≠ 0 ∧ g ≠ 0 ∧ pullback V I R = spanIn R {f} ∧ pullback V d R = spanIn R {g} ∧
      x = f / g} := ⟨1, 1, one_ne_zero, one_ne_zero, by rw [e1, hsR], by rw [e2, hsR], by rw [div_one]⟩
  have hSR : {x | ∃ f g : K, f ≠ 0 ∧ g ≠ 0 ∧ pullback V I R = spanIn R {f} ∧ pullback V d R = spanIn R {g} ∧
      x = f / g} ⊆ (R : Set K) := by
    rintro x ⟨f, g, -, -, hf, hg, rfl⟩
    have uf : ∀ {u : K}, pullback V I R = spanIn R {u} ∨ pullback V d R = spanIn R {u} → IsUnitIn R u := by
      intro u hu
      have hu' : spanIn R {u} = (R : Set K) := by
        rcases hu with hu | hu
        · rw [← hu, e1]
        · rw [← hu, e2]
      have huR : u ∈ (R : Set K) := by
        rw [← hu']; show u ∈ (Submodule.span R {u} : Set K); exact Submodule.subset_span (Set.mem_singleton u)
      exact Seeing.isUnitIn_of_one_mem_spanIn huR (by rw [hu']; exact R.one_mem)
    have hfu := uf (Or.inl hf)
    have hgu := uf (Or.inr hg)
    rw [div_eq_mul_inv]
    exact R.mul_mem hfu.1 hgu.2.2
  show spanIn R _ = spanIn R {1}
  rw [hsR]
  apply le_antisymm (Seeing.spanIn_subset_of_subset hSR)
  intro x hx
  have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hS1)

end res

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem blowupChoice_trivial_over_ge_nine_and_tube_eq (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (S : BlowupChoice RC ff) :
    ((∀ R ∈ S.second.first.trivialLocus, S.tauIdeal R = (R : Set K)) ∧ preimageModel S.tauBlowup S.second.first.trivialLocus = S.second.first.trivialLocus ∧
      ∀ l, ∀ R ∈ S.second.first.trivialLocus, IsDivisorZeroAt (tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l) R) ∧
    (∃ W'' : Model k K, IsFrameBlowupModel ff.model ff.β W'' ∧ IsOpenSubspace S.tauBlowup W'') ∧
    tube ff.model ff.β S.tauBlowup = tube ff.model ff.β S.second.first.upperRegion := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS S.second.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS S.second.first
  obtain ⟨hbI, hbC, hbO, hτI, hτC⟩ := blowupChoice_cutIdeals_isCoherentIdeal_isCosupportedIn K F X π RC hβ h9 hS S
  obtain ⟨hv, -, htube, -, -⟩ :=
    (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM oY S.tauIdeal hτI hτC).1
  refine ⟨?_, hv, htube⟩
  have hsubY : S.second.first.trivialLocus ⊆ S.second.first.upperRegion := fun R hR => hR.elim (fun h => h.1) (fun h => h.1)

  have key : ∀ R ∈ S.second.first.trivialLocus, IsNormalVariety S.second.first.upperRegion ∧
      ((1 : K) ∈ cutIdealAtNine S.second S.cutConstantNine R ∨ ((1 : K) ∈ S.blowupIdeal R ∧ ∀ l, (1 : K) ∈ pushforwardIdeal S.second S.blowupIdeal S.exponent l R)) := by
    intro R hR
    have hY₁v : IsNormalVariety S.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ oY ⟨R, hsubY hR⟩
    refine ⟨hY₁v, ?_⟩
    rcases hR with hR | ⟨hR, hB⟩
    · left; rw [hbO R hR]; exact (R : Subalgebra k K).one_mem
    · right
      have h1 : (1 : K) ∈ pullback ff.model ff.β R := not_not.1 hB
      exact ⟨Seeing.one_mem_of_isCosupportedIn hY₁v S.blowupIdeal_spec.1 S.blowupIdeal_spec.2.1 hR h1,
        fun l => Seeing.one_mem_of_isCosupportedIn hY₁v (S.pushforwardIdealsGood_exponent l).1 (S.pushforwardIdealsGood_exponent l).2.1 hR h1⟩
  have hcb1 : ∀ R ∈ S.second.first.trivialLocus, (1 : K) ∈ addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine) R := fun R hR =>
    (key R hR).2.elim one_mem_sumIdeal_right (fun h => one_mem_sumIdeal_left h.1)
  have hel1 : ∀ R ∈ S.second.first.trivialLocus, ∀ l, (1 : K) ∈ addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) R :=
    fun R hR l => (key R hR).2.elim (fun h => one_mem_sumIdeal_right (one_mem_powIdeal h S.exponent))
      (fun h => one_mem_sumIdeal_left (h.2 l))
  have hτ1 : ∀ R ∈ S.second.first.trivialLocus, (1 : K) ∈ S.tauIdeal R := by
    intro R hR
    refine one_mem_mulIdeal (hcb1 R hR) (one_mem_idealListProd _ ?_)
    intro I hI
    rw [List.mem_ofFn] at hI
    obtain ⟨l, rfl⟩ := hI
    exact hel1 R hR l
  have hτO : ∀ R ∈ S.second.first.trivialLocus, S.tauIdeal R = (R : Set K) := fun R hR =>
    eq_carrier_of_one_mem (key R hR).1 hτI (hsubY hR) (hτ1 R hR)
  have hmem : ∀ R ∈ S.second.first.trivialLocus, R ∈ S.tauBlowup := by
    intro R hR
    refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ (key R hR).1 hτI (hsubY hR)).2 ⟨1, ?_⟩
    rw [hτO R hR, spanIn_singleton_of_isUnitIn (isUnitIn_one_subalgebra R)]
  refine ⟨hτO, ?_, ?_⟩
  · ext R'
    constructor
    · rintro ⟨hR', R, hR, hd⟩
      have hτv : IsNormalVariety S.tauBlowup := ((ChartProperties.normalizedBlowupChartDescription k).var (key R hR).1 hτI).1
      have : R = R' := (ChartProperties.normalVarietyProperties k).dom_eq hτv (hmem R hR) hR' (Seeing.isLocalSubalgebra_of_mem_isVariety hτv hR') hd ⟨le_rfl, subset_rfl⟩
      rw [← this]; exact hR
    · intro hR'
      exact ⟨hmem R' hR', R', hR', ⟨le_rfl, subset_rfl⟩⟩
  · intro l R hR
    have hY₁v := (key R hR).1
    have hbd : IsCoherentIdeal S.second.first.upperRegion (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) := ((ChartProperties.idealSheafAxioms k).ops hbI hbI).2.2.1 S.exponent
    exact cartierQuotient_eq_spanIn_one hY₁v ((ChartProperties.idealSheafAxioms k).ops (S.pushforwardIdealsGood_exponent l).1 hbd).2.1
      (((ChartProperties.idealSheafAxioms k).ops ((ChartProperties.idealSheafAxioms k).ops S.blowupIdeal_spec.1 hbI).2.1 ((ChartProperties.idealSheafAxioms k).ops S.blowupIdeal_spec.1 hbI).2.1).2.2.1 S.exponent)
      (hsubY hR) (hel1 R hR l) (one_mem_powIdeal (hcb1 R hR) S.exponent)

end Foliation.AllRanks.Global.ListedStructures
