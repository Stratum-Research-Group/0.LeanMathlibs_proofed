import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements
import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Compat.Algebra.TrivialLogBlowup
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem isOpenIn_trans' {V V₁ W : Model k K} (h1 : IsOpenSubspace V V₁) (h2 : IsOpenSubspace V₁ W) : IsOpenSubspace V W :=
  ⟨h1.1.trans h2.1, h1.2⟩

theorem isOpenIn_spec_self {A : Subalgebra k K} (hA : IsAffineChart A) : IsOpenSubspace (spec A) (spec A) :=
  ⟨subset_rfl, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩

theorem exists_chart_of_isFrameOpen (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {y : Subalgebra k K} (hy : y ∈ V) : ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V := by
  obtain ⟨W', h1, h2⟩ := hV
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · exact (h2 hB).2.2 y hy
  · exact (h1 hB).2.1.2 y hy

theorem isFrameOpen_of_subset_adaptedNbhd (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : OpenSubsetOfAdaptedNbhdIsFrameOpen K F X π := by
  intro hS ff V hV
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨ff.model, fun _ => ⟨⟨Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal, ⟨Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal ff.model, ?_⟩,
      (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) ff.isNormalVariety).symm⟩,
      isOpenIn_trans' hV ff.isOpenIn_adaptedNbhd, fun R hR _ => hV.1 hR⟩, fun _ => ⟨rfl, hV⟩⟩
  intro R _ f hf
  exact ⟨hf.1, 1, by rw [pow_one]; exact Submodule.subset_span hf.1⟩

theorem exists_chart_principal_divisors (hVar : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {V : Model k K} {t : ℕ} (D : Fin t → IdealSheaf k K)
    (hD : ∀ a, IsCartierOn V (D a)) {y : Subalgebra k K}
    (h0 : ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V) (s : Finset (Fin t)) :
    ∃ A, IsAffineChart A ∧ y ∈ spec A ∧ spec A ⊆ V ∧
      ∀ a ∈ s, ∃ g : K, g ≠ 0 ∧ ∀ R ∈ spec A, D a R = spanIn R {g} := by
  refine Finset.induction_on s ?_ ?_
  · obtain ⟨A, hA, hy, hAV⟩ := h0
    exact ⟨A, hA, hy, hAV, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  · intro a s _ ih
    obtain ⟨A, hA, hy, hAV, hs⟩ := ih
    obtain ⟨A₁, hA₁, hy₁, -, g, hg, hgD⟩ := hD a y (hAV hy)
    have hO : IsOpenSubspace (spec A ∩ spec A₁) (spec A) :=
      hVar.inter (isOpenIn_spec_self hA) (isOpenIn_spec_self hA₁)
    obtain ⟨A₂, hA₂, hy₂, hA₂s⟩ := hO.2 y ⟨hy, hy₁⟩
    refine ⟨A₂, hA₂, hy₂, fun R hR => hAV (hA₂s hR).1, ?_⟩
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨g, hg, fun R hR => hgD R (hA₂s hR).2⟩
    · obtain ⟨g', hg', hD'⟩ := hs b hb
      exact ⟨g', hg', fun R hR => hD' R (hA₂s hR).1⟩

theorem exists_trivialisedAffine (hVar : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    (hL : IsFrameList ff V La) {y : Subalgebra k K} (hy : y ∈ V) :
    ∃ A h, IsTrivializedAffine V La A h ∧ y ∈ spec A := by
  obtain ⟨A, hA, hyA, hAV, hs⟩ :=
    exists_chart_principal_divisors hVar La.divisor (fun a => (hL.2 a).1) (exists_chart_of_isFrameOpen ff hL.1 hy) Finset.univ
  choose g hg using fun a => hs a (Finset.mem_univ a)
  exact ⟨A, g, ⟨hA, hAV, fun a => ⟨(hg a).1, (hg a).2⟩⟩, hyA⟩

theorem listDominatesAt_of_leOn (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : DominatesOfListLE K F X π := by
  intro hS ff V La La' _ hL' hle y hy
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A, h', htr', hyA⟩ := exists_trivialisedAffine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ff hL' hy
  choose b hb using hle
  refine ⟨A, hyA, fun a => h' (b a), h', ⟨htr'.1, htr'.2.1, fun a => ⟨(htr'.2.2 (b a)).1, fun R hR => ?_⟩⟩,
    htr', fun a => ⟨1, le_rfl, Pi.single (b a) 1, fun R _ => ?_, fun b' => ?_⟩⟩
  · rw [← (hb a).1 R (htr'.2.1 hR)]
    exact (htr'.2.2 (b a)).2 R hR
  · have hp : (∏ b', h' b' ^ ((Pi.single (b a) (1 : ℤ) : Fin La'.length → ℤ) b')) = h' (b a) := by
      rw [Fintype.prod_eq_single (b a) (fun b' hb' => by rw [Pi.single_eq_of_ne hb', zpow_zero])]
      simp
    rw [hp, pow_one]
  · by_cases hb' : b' = b a
    · subst hb'
      simp only [Pi.single_eq_same, one_mul, mul_one]
      exact_mod_cast (hb a).2
    · rw [Pi.single_eq_of_ne hb', zero_mul]
      exact dvd_zero _

theorem isListedPiece_of_leOn_of_monotone (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hmono : ListedPieceOfDominates K F X π) : ListedPieceOfListLE K F X π :=
  fun hS ff V La La' hP hL' hle =>
    hmono hS ff V La La' hP hL' (listDominatesAt_of_leOn K F X π hS ff V La La' hP.1 hL' hle)

end Foliation.AllRanks.Global.LocalGoodness
