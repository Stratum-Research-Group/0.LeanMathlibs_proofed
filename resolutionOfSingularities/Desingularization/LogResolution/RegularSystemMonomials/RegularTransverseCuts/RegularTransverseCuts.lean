import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials.RegularTransverseCuts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials IsLocalRing
universe u

theorem regularOfTransverseCut_of_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.RegularOfTransverseCut k := by
  intro K _ _ π ξ R _ c hP hT
  obtain ⟨C, b, hsnc, hcl⟩ := hT
  have hSP := ChartProperties.subalgebraSpectrumProperties k
  have hDF := LogChartProperties.dimensionFormulaAtPoint k
  have hreg := (isRegularLocalRing_and_exists_params_of_snc hSP hDF π R hP ⟨C, hsnc⟩).1
  let mon : (Fin C.r → ℤ) → K := fun a => ((∏ i, C.e i ^ a i : Kˣ) : K)
  have hmonM : ∀ a ∈ C.Q, a ≠ 0 → mon a ∈ LogRegularModels.nonUnits R := by
    intro a ha ha0
    rw [C.maxl]
    exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  have hmonR : ∀ a : Fin C.r → ℤ, (∀ i, 0 ≤ a i) → mon a ∈ R := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0
      simpa [mon] using R.one_mem
    · exact (hmonM a ((hsnc a).2 ha) h0).1
  have hmon_add : ∀ a a' : Fin C.r → ℤ, mon (a + a') = mon a * mon a' := by
    intro a a'
    simp only [mon, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]
  have hmon_single : ∀ i, mon (Pi.single i 1) = (C.e i : K) := by
    intro i
    simp only [mon]
    rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_apply, hj])]
    simp
  have hsingle_nn : ∀ i j, 0 ≤ (Pi.single i (1 : ℤ) : Fin C.r → ℤ) j := by
    intro i j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  have hsingle_ne : ∀ i, (Pi.single i (1 : ℤ) : Fin C.r → ℤ) ≠ 0 := by
    intro i h
    have := congrFun h i
    simp at this
  have heN : ∀ i, (C.e i : K) ∈ LogRegularModels.nonUnits R := by
    intro i
    rw [← hmon_single]
    exact hmonM _ ((hsnc _).2 (hsingle_nn i)) (hsingle_ne i)
  have hyN : ∀ l, C.y l ∈ LogRegularModels.nonUnits R := by
    intro l
    rw [C.maxl]
    exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  let zE : Fin C.r → ↥R := fun i => ⟨(C.e i : K), (heN i).1⟩
  let zY : Fin C.c → ↥R := fun l => ⟨C.y l, (hyN l).1⟩
  let z : Fin (C.r + C.c) → ↥R := Fin.append zE zY
  have hzE : ∀ i, ((z (Fin.castAdd C.c i) : ↥R) : K) = (C.e i : K) := by
    intro i
    simp [z, zE]
  have hzY : ∀ l, ((z (Fin.natAdd C.r l) : ↥R) : K) = C.y l := by
    intro l
    simp [z, zY]
  have hmax : ∀ x : ↥R, x ∈ IsLocalRing.maximalIdeal ↥R ↔ (x : K) ∈ LogRegularModels.nonUnits R := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hSP.isU_iff x]
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal ↥R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, hmax]
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · rw [hzE]; exact heN i
      · rw [hzY]; exact hyN l
    · intro x hx
      rw [hmax, C.maxl] at hx
      have key : Submodule.span ↥R ({f : K | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ↑(∏ i, C.e i ^ a i)} ∪ Set.range C.y)
          ≤ Submodule.map (Algebra.linearMap ↥R K) (Ideal.span (Set.range z)) := by
        rw [Submodule.span_le]
        rintro f (⟨a, ha, ha0, rfl⟩ | ⟨l, rfl⟩)
        · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
            by_contra h
            push_neg at h
            exact ha0 (funext h)
          have hai : 0 ≤ a i := (hsnc a).1 ha i
          have hnn : ∀ j, 0 ≤ (a - Pi.single i 1 : Fin C.r → ℤ) j := by
            intro j
            by_cases h : j = i
            · subst h
              simp
              omega
            · simp [Pi.single_apply, h]
              exact (hsnc a).1 ha j
          have hsplit : mon a = mon (a - Pi.single i 1) * (C.e i : K) := by
            rw [← hmon_single, ← hmon_add, sub_add_cancel]
          refine ⟨⟨mon (a - Pi.single i 1), hmonR _ hnn⟩ * z (Fin.castAdd C.c i), ?_, ?_⟩
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
          · change ((⟨mon (a - Pi.single i 1), hmonR _ hnn⟩ * z (Fin.castAdd C.c i) : ↥R) : K) = mon a
            rw [Subalgebra.coe_mul, hzE, hsplit]
        · exact ⟨z (Fin.natAdd C.r l), Ideal.subset_span ⟨_, rfl⟩, hzY l⟩
      obtain ⟨x', hx', hxx⟩ := key hx
      have : x' = x := Subtype.ext hxx
      rwa [← this]
  have htrRes := trdeg_residueField_eq R C.W C.res
  unfold DimensionFormulaAtPoint at hDF
  obtain ⟨h, d', hdimh, htr, hsum⟩ := hDF K R (C.r + C.c + C.d) hP C.dim
  have hd' : d' = C.d := by
    rw [htrRes] at htr
    exact_mod_cast htr.symm
  have hdim : ringKrullDim ↥R = ↑(C.r + C.c) := by
    rw [hdimh]
    congr 1
    omega
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := C.bdry
  have ha₀nn : ∀ i, 0 ≤ a₀ i := (hsnc a₀).1 ha₀
  have ha₀pos : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨n, hn⟩ := hcof (Pi.single i 1) ((hsnc _).2 (hsingle_nn i))
    have h1 := (hsnc _).1 hn i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same] at h1
    rcases (show a₀ i = 0 ∨ 1 ≤ a₀ i by have := ha₀nn i; omega) with h0 | h0
    · rw [h0, smul_zero] at h1
      omega
    · exact h0
  have hrad_eq : ∀ P E : K, (∃ u ∈ R, P = u * E) → (∃ N : ℕ, ∃ v ∈ R, E ^ N = v * P) →
      LogRegularModels.radical R {P} = LogRegularModels.radical R {E} := by
    rintro P E ⟨u, hu, hPE⟩ ⟨N, v, hv, hEP⟩
    have hsm : ∀ (r : ↥R) (x : K), r • x = (r : K) * x := fun r x => rfl
    ext f
    simp only [LogRegularModels.radical, LogRegularModels.spanIn, Set.mem_setOf_eq, SetLike.mem_coe,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hf, n, r, hr⟩
      refine ⟨hf, n, r * ⟨u, hu⟩, ?_⟩
      simp only [hsm] at hr ⊢
      rw [← hr, hPE, Subalgebra.coe_mul]
      ring
    · rintro ⟨hf, n, r, hr⟩
      refine ⟨hf, n * N, r ^ N * ⟨v, hv⟩, ?_⟩
      simp only [hsm] at hr ⊢
      rw [pow_mul, ← hr, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_pow, hEP]
      ring
  let S : Finset (Fin (C.r + C.c)) := Finset.univ.image (Fin.castAdd C.c)
  let S' : Finset (Fin (C.r + C.c)) := Finset.univ.image (fun l => Fin.natAdd C.r (b l))
  have hprodS : ((∏ i ∈ S, z i : ↥R) : K) = mon 1 := by
    rw [show ((∏ i ∈ S, z i : ↥R) : K) = ∏ i ∈ S, (z i : K) from map_prod R.val (fun i => z i) S,
      Finset.prod_image (fun x _ y _ h => Fin.castAdd_injective _ _ h)]
    simp only [hzE, mon, Pi.one_apply, zpow_one, Units.coe_prod]
  refine ⟨hreg, C.r + C.c, z, S, S', hspan, hdim, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [S, S', Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨l, hl⟩ := hx'
    have := congrArg Fin.val hl
    simp at this
    omega
  · rw [hprodS]
    refine hrad.trans (hrad_eq (mon a₀) (mon 1) ⟨mon (a₀ - 1), hmonR _ ?_, ?_⟩ ?_)
    · intro i
      have := ha₀pos i
      simp
      omega
    · rw [← hmon_add, sub_add_cancel]
    · refine ⟨∑ i, (a₀ i).toNat, mon ((∑ i, (a₀ i).toNat) • (1 : Fin C.r → ℤ) - a₀), hmonR _ ?_, ?_⟩
      · intro i
        have h1 : (a₀ i).toNat ≤ ∑ j, (a₀ j).toNat :=
          Finset.single_le_sum (f := fun j => (a₀ j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 := ha₀nn i
        have h3 : ((a₀ i).toNat : ℤ) = a₀ i := Int.toNat_of_nonneg h2
        have h4 : ((a₀ i).toNat : ℤ) ≤ ((∑ j, (a₀ j).toNat : ℕ) : ℤ) := by exact_mod_cast h1
        have h5 : ((∑ j, (a₀ j).toNat) • (1 : Fin C.r → ℤ) - a₀) i = ((∑ j, (a₀ j).toNat : ℕ) : ℤ) - a₀ i := by
          simp [nsmul_eq_mul]
        rw [h5]
        linarith
      · have hpow : ∀ n : ℕ, mon (n • (1 : Fin C.r → ℤ)) = mon 1 ^ n := by
          intro n
          induction n with
          | zero => simp [mon]
          | succ n ih => rw [succ_nsmul, hmon_add, ih, pow_succ]
        rw [← hpow, ← hmon_add, sub_add_cancel]
  · rw [hcl]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, S']
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨_, ⟨l, rfl⟩, hzY (b l)⟩
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l, (hzY (b l)).symm⟩

end Desingularization.LogResolution.RegularSystemMonomials.RegularTransverseCuts
