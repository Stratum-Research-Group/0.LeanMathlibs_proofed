import Foliation.AllRanks.Global.LocalGoodness.EffectiveLists

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem exists_uniform_bound_of_finite {ι : Type*} {s : Set ι} (hs : s.Finite) {P : ι → ℕ → Prop}
    (h : ∀ i ∈ s, ∃ N, ∀ C, N ≤ C → P i C) : ∃ N, ∀ C, N ≤ C → ∀ i ∈ s, P i C := by
  have h' : ∀ i, ∃ N, i ∈ s → ∀ C, N ≤ C → P i C := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨N, hN⟩ := h i hi; exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose N hN using h'
  exact ⟨hs.toFinset.sup N, fun C hC i hi => hN i hi C (le_trans (Finset.le_sup (hs.mem_toFinset.2 hi)) hC)⟩

theorem mem_of_spanIn_pull_β_eq (ff : FrameData K F X π) {A : Subalgebra k K} {g : K}
    (hg : ∀ R ∈ spec A, pullback ff.model ff.β R = spanIn R {g}) : g ∈ A :=
  Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_forall_mem_spec.2 fun R hR => by
    have : g ∈ spanIn R {g} := Submodule.mem_span_singleton_self g
    rw [← hg R hR] at this
    exact pull_subset_self (β_subset_self ff) this

theorem exists_pow_mul_mem_chart [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) (a : Fin La.length) {h g : K}
    (hh : ∀ R ∈ spec A, La.divisor a R = spanIn R {h}) (hg0 : g ≠ 0)
    (hg : ∀ R ∈ spec A, pullback ff.model ff.β R = spanIn R {g}) :
    ∃ N, h * g ^ N ∈ A := by
  have hgA : g ∈ A := mem_of_spanIn_pull_β_eq ff hg
  obtain ⟨hAc, hAsp⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hA hgA hg0
  have hhA : h ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A g := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_forall_mem_spec.2 fun R hR => by
    rw [hAsp] at hR
    obtain ⟨hRA, hU⟩ := hR
    have hnot : ¬ ff.IsOverResidualLocus R := by
      unfold FrameData.IsOverResidualLocus
      rw [not_not, hg R hRA]
      have : (1 : K) = (⟨g⁻¹, hU.2.2⟩ : R) • g := by
        rw [Algebra.smul_def]; exact (inv_mul_cancel₀ hg0).symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hz := (hL.2 a).2.1 R (hAV hRA) hnot
    have : h ∈ spanIn R {h} := Submodule.mem_span_singleton_self h
    rw [← hh R hRA] at this
    unfold IsDivisorZeroAt at hz
    rw [hz] at this
    exact spanIn_subset_of_subset (by rintro x rfl; exact R.one_mem) this
  obtain ⟨n, hn⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_away_iff hgA hg0).1 hhA
  exact ⟨n, by rw [mul_comm]; exact hn⟩

theorem exists_chart_principal_list_and_β [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) (hCart : IsCartierOn V (pullback ff.model ff.β)) {y : Subalgebra k K} (hy : y ∈ V) :
    ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V ∧ ∃ h : Fin La.length → K, ∃ g : K, g ≠ 0 ∧
      (∀ a, ∀ R ∈ spec A, La.divisor a R = spanIn R {h a}) ∧ ∀ R ∈ spec A, pullback ff.model ff.β R = spanIn R {g} := by
  have hCall : ∀ i, IsCartierOn V (Fin.append La.divisor (fun _ : Fin 1 => pullback ff.model ff.β) i) := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact (hL.2 a).1
    · rw [Fin.append_right]; exact hCart
  obtain ⟨A, hA, hyA, hAV, hs⟩ := exists_chart_principal_divisors (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) _ hCall (exists_chart_of_isFrameOpen ff hL.1 hy)
    Finset.univ
  choose q hq using fun i => hs i (Finset.mem_univ i)
  refine ⟨A, hA, hyA, hAV, fun a => q (Fin.castAdd 1 a), q (Fin.natAdd La.length 0), ?_, fun a => ?_, ?_⟩
  · have := (hq (Fin.natAdd La.length 0)).1; exact this
  · have := (hq (Fin.castAdd 1 a)).2
    rw [Fin.append_left] at this
    exact this
  · have := (hq (Fin.natAdd La.length 0)).2
    rw [Fin.append_right] at this
    exact this

variable (K F X π) in

theorem effectiveListEventually : EffectiveListEventually K F X π := by
  intro hS ff V La hL hprinc hCart
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨WV, hWV, hVWV, -⟩ := exists_ambientVariety_of_isFrameOpen ff hL.1
  obtain ⟨⟨s, hsfin, -, hschart, hWVeq⟩, -⟩ := hWV

  let Good : Subalgebra k K → K → Prop := fun B f => f ∈ B ∧ f ≠ 0 ∧ ∃ N, ∀ C, N ≤ C → ∀ a, ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away B f),
    divisorAdd (La.divisor a) (divisorNsmul (pullback ff.model ff.β) C) R ⊆ (R : Set K)

  have step1 : ∀ B, IsAffineChart B → ∀ R ∈ V, R ∈ spec B → ∃ f, Good B f ∧ IsUnitIn R f := by
    intro B hB R hR hRB
    obtain ⟨A, hA, hRA, hAV, h, g, hg0, hh, hg⟩ := exists_chart_principal_list_and_β ff hL hCart hR
    obtain ⟨f, hfA, f', hf'B, hfU, hf'U, heq⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).refine hA hB hRA hRB
    have hgA : g ∈ A := mem_of_spanIn_pull_β_eq ff hg
    have hN : ∀ a ∈ (Set.univ : Set (Fin La.length)), ∃ N, ∀ C, N ≤ C → h a * g ^ C ∈ A := by
      intro a _
      obtain ⟨N, hN⟩ := exists_pow_mul_mem_chart ff hL hA hAV a (hh a) hg0 hg
      refine ⟨N, fun C hC => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hC
      rw [pow_add, ← mul_assoc]
      exact mul_mem hN (pow_mem hgA d)
    obtain ⟨N, hN'⟩ := exists_uniform_bound_of_finite Set.finite_univ hN
    have hf'0 : f' ≠ 0 := hf'U.2.1
    have hf0 : f ≠ 0 := hfU.2.1
    refine ⟨f', ⟨hf'B, hf'0, N, fun C hC a R' hR' => ?_⟩, hf'U⟩
    rw [← heq] at hR'
    have hR'A : R' ∈ spec A := spec_away_le hA hfA hf0 hR'
    rw [divisorAdd_eq_spanIn_mul (hh a R' hR'A) (divisorNsmul_eq_spanIn_pow (hg R' hR'A) C)]
    exact spanIn_subset_of_subset (by rintro x rfl; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'A (hN' C hC a (Set.mem_univ a)))

  have step2 : ∀ B ∈ s, ∃ N, ∀ C, N ≤ C → ∀ a, ∀ R ∈ V, R ∈ spec B →
      divisorAdd (La.divisor a) (divisorNsmul (pullback ff.model ff.β) C) R ⊆ (R : Set K) := by
    intro B hBs
    have hB := hschart B hBs
    obtain ⟨T', hT'T, hT'fin, hcov⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_finite_subset_covering_spec k hB (T := {f | Good B f}) (fun f hf => hf.1)
    obtain ⟨N, hN⟩ := exists_uniform_bound_of_finite hT'fin (P := fun f C => ∀ a, ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away B f),
      divisorAdd (La.divisor a) (divisorNsmul (pullback ff.model ff.β) C) R ⊆ (R : Set K)) (fun f hf => (hT'T hf).2.2)
    refine ⟨N, fun C hC a R hR hRB => ?_⟩
    obtain ⟨f, hf, hU⟩ := step1 B hB R hR hRB
    obtain ⟨f', hf', hU'⟩ := hcov R hRB ⟨f, hf, hU⟩
    have hR' : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away B f') := by
      rw [(Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hB (hT'T hf').1 (hT'T hf').2.1).2]; exact ⟨hRB, hU'⟩
    exact hN C hC f' hf' a R hR'
  obtain ⟨C₀, hC₀⟩ := exists_uniform_bound_of_finite hsfin step2
  refine ⟨C₀, fun C hC a R hR => ?_⟩
  have hRW : R ∈ ⋃ A ∈ s, spec A := by rw [← hWVeq]; exact hVWV.1 hR
  obtain ⟨B, hBs, hRB⟩ := Set.mem_iUnion₂.1 hRW
  exact hC₀ C hC B hBs a R hR hRB

theorem effectiveListIsListedPiece_of_dominates (hβI : JoinOfModels.FrameReducedIdealIsIdeal.{u}) (hmono : ListedPieceOfDominates K F X π) : EffectiveListIsListedPiece K F X π :=
  effectiveListIsListedPiece_of_dominates_eventually hβI hmono (effectiveListEventually K F X π)

theorem effectiveListIsListedPiece_of_goodStar_kummerData (hβI : JoinOfModels.FrameReducedIdealIsIdeal.{u}) (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π)
    (hg2 : GoodStarEtaleDescent K F X π) (hKD : TrivializedAffineKummerData K F X π) (hLoc : TsharpLocalToGlobal K F) :
    EffectiveListIsListedPiece K F X π :=
  effectiveListIsListedPiece_of_dominates hβI (listedPieceOfDominates_of_goodStar_kummerData hg0 hg1 hg2 hKD hLoc)

end Foliation.AllRanks.Global.LocalGoodness
