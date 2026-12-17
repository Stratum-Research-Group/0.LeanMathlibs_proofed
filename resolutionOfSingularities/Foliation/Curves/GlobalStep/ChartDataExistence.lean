import Foliation.Curves.GlobalStep.LeastValuesAndBlowupGenerator
import Foliation.Curves.GlobalStep.RootChartExistence
import Foliation.Curves.GlobalStep.SpreadingOfDeltaEquation
import Foliation.Curves.GlobalStep.DivisorialValuationExtension
import Foliation.Curves.GlobalStep.KummerRootDerivation
import Foliation.Curves.GlobalStep.BlowupSeesMinimum
import Foliation.Curves.GlobalStep.KummerStepLemmas

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

theorem exists_rootChart_with_given_list {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W V : Model k K) (A : Subalgebra k K) (hA : IsAffineChart A) (hAV : spec A ⊆ V)
    (l : K) (hl : ∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l)
    (m : ℕ) (hm : 0 < m) (G : K) (hG : ∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G)
    (r : ℕ) (T : Fin r → K) (hT0 : ∀ i, T i ≠ 0)
    (hTE : ∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (ch : KummerChart D X W V L), ch.A = A ∧ ch.l = l ∧ ch.m = m ∧ ch.G = G ∧
        (∀ j, ∃ i, ch.T i = T j) ∧ ∀ i, ∃ j, ch.T i = T j := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Ω := AlgebraicClosure K
  choose g hg using IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω G) hm
  choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (T i)) hm
  let S : Set Ω := insert g (Set.range t)
  let E : IntermediateField K Ω := IntermediateField.adjoin K S
  have hSint : ∀ x ∈ S, IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow hm (by rw [hg]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow hm (by rw [ht i]; exact isIntegral_algebraMap)
  have : Finite S := ((Set.finite_range t).insert g).to_subtype
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hSint
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  let g' : E := ⟨g, IntermediateField.subset_adjoin K S (Set.mem_insert g _)⟩
  let t' : Fin r → E := fun i => ⟨t i, IntermediateField.subset_adjoin K S (Set.mem_insert_of_mem g ⟨i, rfl⟩)⟩
  have hg' : g' ^ m = algebraMap K E G := Subtype.ext (by simpa using hg)
  have ht' : ∀ i, t' i ^ m = algebraMap K E (T i) := fun i => Subtype.ext (by simpa using ht i)
  have hgen : IntermediateField.adjoin K (insert g' (Set.range t')) = ⊤ := by
    have e : insert g' (Set.range t') = (Subtype.val : E → Ω) ⁻¹' S := by
      ext x; constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Set.mem_insert g _
        · exact Set.mem_insert_of_mem g ⟨i, rfl⟩
      · rintro (h | ⟨i, h⟩)
        · left; exact Subtype.ext h
        · right; exact ⟨i, Subtype.ext h⟩
    rw [e]; exact adjoin_preimage_eq_top S
  let D₀ : Derivation k K E :=
    ((LinearMap.mulLeft K (g'⁻¹ * algebraMap K E l)).comp (Algebra.linearMap K E)).compDer D
  obtain ⟨δ, hδ⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := E) (M := E) D₀
  have hδeq : ∀ a : K, δ (algebraMap K E a) = g'⁻¹ * algebraMap K E (l * D a) := by
    intro a
    have := congrArg (fun d : Derivation k K E => d a) hδ
    simp only [Derivation.compAlgebraMap_apply] at this
    rw [this, map_mul, ← mul_assoc]
    rfl
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    { A := A, isChart := hA, spec_subset := hAV, l := l, isGeneratorAt := hl, m := m, m_pos := hm, G := G, isDeltaLocalEquation := hG, r := r, T := T,
      T_ne_zero := hT0, T_isUnit_off_nonGoodLocus := hTE, g := g', t := t', g_pow := hg', t_pow := ht', adjoin_eq_top := hgen, δ := δ,
      δ_eq := hδeq, A' := integralClosureInExtension A E, A'_eq := coe_integralClosureInExtension A E }, rfl, rfl, rfl, rfl, fun j => ⟨j, rfl⟩,
    fun i => ⟨i, rfl⟩⟩

end

section

section loc
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_integralClosure_of_isIntegral_of_le {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {A R₀ : Subalgebra k K}
    (hAR : A ≤ R₀) (Ot : Subalgebra k L)
    (hOt : (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ R₀) ∧ p.eval₂ (algebraMap K L) x = 0})
    {x : L} (hx : IsIntegral A x) : x ∈ Ot := by
  obtain ⟨q, hqm, hq⟩ := hx
  have : x ∈ (Ot : Set L) := by
    rw [hOt]
    refine ⟨q.map (algebraMap A K), hqm.map _, fun j => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact hAR (q.coeff j).2
    · rw [Polynomial.eval₂_map]; exact hq
  exact this

end loc

end

theorem valuationChartDataExists : ValuationChartDataExists.{u} := by
  intro k K _ _ _ _ D X W β hX hF G ν hν R R₀ hcfg
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have h4 := bracketPushforwardIntegralClosureBound.{u}
  obtain ⟨hRS, hνR, hRZ, hχ, hd⟩ := hcfg
  have hνR₀ : ValuationDominates ν (R₀ : Set K) := valuationDominates_of_dominates_down hνR hd
  have hV := isPreGood_chiNonnegPart₀ hX hF G
  have hW₀ := isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G
  have hW₀v := GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.pairData
  have hVopen : IsOpenSubspace G.pairData.chiNonnegPart₀ G.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.pairData
  have hVv : IsNormalVariety G.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVopen ⟨R₀, hχ⟩
  have hR₀V : R₀ ∈ G.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData hχ
  have hV₀v : IsNormalVariety G.pairData.structureSpace₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, hR₀V⟩
  have hm := G.divisorData.isTauAndBIdeals.1
  have heqV : ∀ R' ∈ G.pairData.chiNonnegPart₀, ∃ g, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R' g :=
    fun R' h => G.divisorData.isTauAndBIdeals.2.2.1 R' (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData h)
  obtain ⟨A1, hA1, hR₀A1, hA1V, ⟨l, hl⟩, ⟨G1, hG1⟩⟩ :=
    chartsWithGeneratorCover k K D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ hX hW₀ hV G.divisorData.tauMult hm heqV R₀ hχ
  have hVW : LiesOver G.pairData.chiNonnegPart₀ W := fun R' h => GluingDivisorData.normalizedBlowup₀_over_base hX hF G.pairData R' (hVopen.1 h)
  have hWX : LiesOver W X := by
    obtain ⟨J₀, hJ₀, -, hWeq, -⟩ := hF.1
    rw [hWeq]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hX.1 hJ₀).2.1.1
  have hVX : LiesOver G.pairData.chiNonnegPart₀ X := Seeing.over_trans hVW hWX

  have hIτ : IsCoherentIdeal G.pairData.chiNonnegPart₀ G.divisorData.Iτ := GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_Iτ G.divisorData) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData)
  have hIb : IsCoherentIdeal G.pairData.chiNonnegPart₀ G.divisorData.bIdeal := GluingDivisorData.isCoherentIdeal_of_subset (GluingDivisorData.isCoherentIdeal_Ib G.divisorData) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData)
  have hIτZ : IsCosupportedInNonGoodLocus D X G.pairData.chiNonnegPart₀ G.divisorData.Iτ :=
    isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hVv hVW hIτ (GluingDivisorData.isCosupportedIn_of_subset (GluingDivisorData.isCosupportedIn_Iτ G.divisorData) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData))
  have hIbZ : IsCosupportedInNonGoodLocus D X G.pairData.chiNonnegPart₀ G.divisorData.bIdeal :=
    isCosupportedInNonGoodLocus_of_isCosupportedIn_pull hX hF hVv hVW hIb (GluingDivisorData.isCosupportedIn_of_subset (GluingDivisorData.isCosupportedIn_Ib G.divisorData) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ G.pairData))
  have hπI : IsCoherentIdeal G.pairData.chiNonnegPart₀ (nonGoodIdealPullback D X) := ((ChartProperties.idealSheafAxioms k).pull_idl hX.1 (Seeing.isOpenIn_self hVv) hVX hX.2.1).1
  have hπZ : IsCosupportedInNonGoodLocus D X G.pairData.chiNonnegPart₀ (nonGoodIdealPullback D X) := by
    refine ⟨hπI, fun R' hR' x hx => ⟨Seeing.isCoherentIdeal_subset hVv hπI hR' hx, 1, ?_⟩⟩
    rw [pow_one, Seeing.spanIn_isCoherentIdeal_eq hVv hπI hR']; exact hx

  have hgen_at : ∀ J : IdealSheaf k K, IsCoherentIdeal G.pairData.structureSpace₀ J → IsPrincipalAt J R₀ → ∃ g, g ≠ 0 ∧ J R₀ = spanIn R₀ {g} := by
    intro J hJ hp
    obtain ⟨g, hg⟩ := hp
    refine ⟨g, ?_, hg⟩
    have hpg : pullback G.pairData.structureSpace₀ J R₀ = spanIn R₀ {g} := by rw [(ChartProperties.idealSheafAxioms k).pull_self hV₀v hJ hR₀V]; exact hg
    exact Seeing.pull_generator_ne_zero hV₀v hJ hR₀V (Seeing.dominates_refl R₀) hpg
  obtain ⟨gτ, hgτ0, hgτ⟩ := hgen_at _ (GluingDivisorData.isCoherentIdeal_Iτ G.divisorData) (G.divisorData.isTauAndBIdeals.2.2.2.2.1 R₀ hR₀V)
  obtain ⟨gb, hgb0, hgb⟩ := hgen_at _ (GluingDivisorData.isCoherentIdeal_Ib G.divisorData) (G.divisorData.isTauAndBIdeals.2.2.2.2.2.2.2.2.1 R₀ hR₀V)
  obtain ⟨-, -, -, -, hπp⟩ := hW₀
  obtain ⟨gπ, hgπ0, hgπ⟩ := hπp R₀ (hVopen.1 hχ)
  obtain ⟨A2, hA2, hR₀A2, hA2V, Tτ, hTτA, hTτ0, hTτ⟩ := GluingDivisorData.exists_chart_generator_of_eq_spanIn hVv hIτ hχ hgτ0 hgτ
  obtain ⟨A3, hA3, hR₀A3, hA3V, Tb, hTbA, hTb0, hTb⟩ := GluingDivisorData.exists_chart_generator_of_eq_spanIn hVv hIb hχ hgb0 hgb
  obtain ⟨A4, hA4, hR₀A4, hA4V, Tπ, hTπA, hTπ0, hTπ⟩ := GluingDivisorData.exists_chart_generator_of_eq_spanIn hVv hπI hχ hgπ0 hgπ
  obtain ⟨C1, hC1, hR₀C1, hC1A1, hC1A2, hA1C1, hA2C1⟩ := GluingDivisorData.exists_common_chart hA1 hA2 hR₀A1 hR₀A2
  obtain ⟨C2, hC2, hR₀C2, hC2C1, hC2A3, hC1C2, hA3C2⟩ := GluingDivisorData.exists_common_chart hC1 hA3 hR₀C1 hR₀A3
  obtain ⟨C, hC, hR₀C, hCC2, hCA4, hC2C, hA4C⟩ := GluingDivisorData.exists_common_chart hC2 hA4 hR₀C2 hR₀A4
  have hCA1 : spec C ⊆ spec A1 := hCC2.trans (hC2C1.trans hC1A1)
  have hCA2 : spec C ⊆ spec A2 := hCC2.trans (hC2C1.trans hC1A2)
  have hCA3 : spec C ⊆ spec A3 := hCC2.trans hC2A3
  have hCV : spec C ⊆ G.pairData.chiNonnegPart₀ := hCA1.trans hA1V
  have hTτC : Tτ ∈ C := hC2C (hC1C2 (hA2C1 hTτA))
  have hTbC : Tb ∈ C := hC2C (hA3C2 hTbA)
  have hTπC : Tπ ∈ C := hA4C hTπA

  obtain ⟨Sa, hSaf, hSaC, -, hSa⟩ := G.divisorData.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart.1 C hC hCV
  obtain ⟨Sp, hSpf, hSpC, -, hSp⟩ := G.divisorData.twistedPowIdeal_spec.2.1 C hC hCV
  obtain ⟨r₁, fa, hfa⟩ := hSaf.fin_embedding
  obtain ⟨r₂, fp, hfp⟩ := hSpf.fin_embedding

  let T : Fin 3 → K := ![Tτ, Tb, Tπ]
  have hT0 : ∀ i, T i ≠ 0 := by
    intro i; fin_cases i
    · exact hTτ0
    · exact hTb0
    · exact hTπ0
  have hunit : ∀ R' ∈ spec C, R' ∉ preimageNonGoodLocus D X G.pairData.normalizedBlowup₀ → ∀ i, IsUnitIn R' (T i) := by
    intro R' hR' hn i
    have hW₀' := isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G
    fin_cases i
    · obtain ⟨h1, h2⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW₀' hV hIτZ (hCV hR') hn (hTτ R' (hCA2 hR'))
      exact ⟨h1, hTτ0, h2⟩
    · obtain ⟨h1, h2⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW₀' hV hIbZ (hCV hR') hn (hTb R' (hCA3 hR'))
      exact ⟨h1, hTb0, h2⟩
    · obtain ⟨h1, h2⟩ := generator_isUnit_of_not_mem_preimageNonGoodLocus hX hW₀' hV hπZ (hCV hR') hn (hTπ R' (hCA4 hR'))
      exact ⟨h1, hTπ0, h2⟩
  have hTE : ∀ E, IsPrimeDivisorPoint G.pairData.normalizedBlowup₀ E → E ∈ spec C → E ∉ preimageNonGoodLocus D X G.pairData.normalizedBlowup₀ → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E :=
    fun E _ hE hn i => ⟨(hunit E hE hn i).1, (hunit E hE hn i).2.2⟩
  obtain ⟨L, _, _, _, _, ch, hchA, -, hchm, -, hT1, hT2⟩ := exists_rootChart_with_given_list D X G.pairData.normalizedBlowup₀ G.pairData.chiNonnegPart₀ C hC hCV l
    (fun R' h => hl R' (hCA1 h)) G.divisorData.tauMult hm G1 (fun R' h => hG1 R' (hCA1 h)) 3 T hT0 hTE
  obtain ⟨i₀, hi₀⟩ := hT1 0
  obtain ⟨i₁, hi₁⟩ := hT1 1
  obtain ⟨iπ, hiπ⟩ := hT1 2
  have hi₀' : ch.T i₀ = Tτ := hi₀
  have hi₁' : ch.T i₁ = Tb := hi₁
  have hiπ' : ch.T iπ = Tπ := hiπ
  have hZ : ∀ R' ∈ spec ch.A, R' ∉ preimageNonGoodLocus D X G.pairData.normalizedBlowup₀ → ∀ i, IsUnitIn R' (ch.T i) := by
    intro R' hR' hn i; obtain ⟨j, hj⟩ := hT2 i; rw [hj]; exact hunit R' (hchA ▸ hR') hn j
  have hR₀ch : R₀ ∈ spec ch.A := by rw [hchA]; exact hR₀C
  have hchR₀ : ch.A ≤ R₀ := GluingDivisorData.le_of_mem_spec hR₀ch

  have hR₀loc : IsLocalSubalgebra R₀ := GluingDivisorData.isLocalSubalgebra_of_mem_spec hR₀C
  have hRloc : IsLocalSubalgebra R := by
    have hR'' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by rw [← sig0_eq_nbl hX hF h4 G]; exact hRS
    obtain ⟨R₁, hR₁, -⟩ := over_nbl_self _ _ R hR''
    have hS := GluingDivisorData.isVariety_Sig' hX hF G.divisorData (GluingDivisorData.v₀'_nonempty_of_mem_Sig' G.divisorData hR₁)
    exact Seeing.isLocalSubalgebra_of_mem_isVariety ((ChartProperties.normalizedBlowupChartDescription k).var hS (GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData h4 G.secondMult)).1 hR''
  have hπNU : Tπ ∈ nonUnits R₀ := by
    refine ⟨hchR₀ (hchA ▸ hTπC), fun hu => ?_⟩
    obtain ⟨-, OX, hOX, hdRX, hn⟩ := hRZ
    obtain ⟨OX₀, hOX₀, hd0⟩ := exists_centre_of_isPrincipalizingBlowupModel (isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G) (hVopen.1 hχ)
    have hOXe : OX = OX₀ := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hOX hOX₀ hRloc hdRX (Seeing.dominates_trans hd hd0)
    subst hOXe
    have h1 : (1 : K) ∈ nonGoodIdealPullback D X R₀ := by
      rw [hTπ R₀ hR₀A4]
      have : (1 : K) = (⟨Tπ⁻¹, hu.2.2⟩ : R₀) • Tπ := by rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hTπ0]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h2 : nonGoodIdealPullback D X R₀ = spanIn R₀ (nonGoodLocusIdeal D X OX) := (ChartProperties.idealSheafAxioms k).pull_at hX.1 hOX hR₀loc hd0
    rw [h2] at h1
    have hsub : nonGoodLocusIdeal D X OX ⊆ nonUnits R₀ := fun f hf => hd0.2 (hf.2 OX hOX le_rfl hn)
    have h3 : spanIn R₀ (nonGoodLocusIdeal D X OX) ⊆ nonUnits R₀ := by
      rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hR₀loc]; exact Submodule.span_mono hsub
    exact (h3 h1).2 ⟨R₀.one_mem, one_ne_zero, by rw [inv_one]; exact R₀.one_mem⟩

  haveI := finiteDimensional_kummerChart' ch
  obtain ⟨e, μ', he, hdiv', hres', hcen'⟩ := exists_divisorial_extension_centred_on_normalisation k K L ν hν
  obtain ⟨Ot, hOt⟩ := exists_normalisation_subalgebra R₀ L
  obtain ⟨M, -, hval, -⟩ := hcen' R₀ hνR₀ Ot hOt
  have hcen : ∀ x ∈ ch.A', 0 ≤ μ' x := by
    intro x hx
    have hxi : IsIntegral ch.A x := by rw [← SetLike.mem_coe, ch.A'_eq] at hx; exact hx
    have hxO := mem_integralClosure_of_isIntegral_of_le hchR₀ Ot hOt hxi
    exact (hval x (le_localizationAt Ot M hxO)).1
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨
    { chart := ch, chart_index_eq := hchm, mem_spec_chart := hR₀ch,
      tauIndex := i₀, hτ := fun R' h => by rw [hi₀']; exact hTτ R' (hCA2 (hchA ▸ h)),
      boundaryIndex := i₁, boundaryIdeal_eq := fun R' h => by rw [hi₁']; exact hTb R' (hCA3 (hchA ▸ h)),
      iπ := iπ, hπA := by rw [hiπ', hchA]; exact hTπC, hπ := by rw [hiπ']; exact hπNU,
      numFirstGens := r₁, firstGens := fa, firstGens_generate := ⟨by rw [hfa, hchA]; exact hSaC, fun R' h => by rw [hfa]; exact hSa R' (hchA ▸ h)⟩,
      numSecondGens := r₂, secondGens := fp, secondGens_generate := ⟨by rw [hfp, hchA]; exact hSpC, fun R' h => by rw [hfp]; exact hSp R' (hchA ▸ h)⟩,
      μ := μ', ramificationIndex := e, ramificationIndex_pos := he, restrict_eq_nsmul := hres', isDivisorial := hdiv', nonneg_on_integralClosure := hcen, isUnitIn_off_preimageNonGoodLocus := hZ }⟩⟩

end Foliation.Curves.GlobalStep
