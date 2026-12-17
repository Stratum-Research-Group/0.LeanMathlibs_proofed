import Foliation.Curves.LocalToGlobal.BlowupModelTransport
import Foliation.Curves.LocalToGlobal.VeryGoodTransport
import Foliation.Curves.LocalToGlobal.IntersectionAsLocalisedNormalisation
import Foliation.Curves.LocalToGlobal.VarietyNoetherianFractions
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Curves.GlobalStep.ModelIdealBasics

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep Local.Derivations

section Aux

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {S R' R : Subalgebra k K} (h1 : Dominates S R') (h2 : Dominates R' R) : Dominates S R :=
  ⟨le_trans h2.1 h1.1, subset_trans h2.2 h1.2⟩

theorem spanIn_spanIn {R S : Subalgebra k K} (hRS : R ≤ S) (T : Set K) :
    spanIn S (spanIn R T) = spanIn S T := by
  apply le_antisymm (α := Set K)
  · intro x hx
    unfold spanIn at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    intro y hy
    refine Submodule.span_induction (p := fun y _ => y ∈ (Submodule.span S T : Set K)) ?_ ?_ ?_ ?_ hy
    · intro z hz; exact Submodule.subset_span hz
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      have : (r • a : K) = (⟨(r : K), hRS r.2⟩ : S) • a := rfl
      rw [this]; exact Submodule.smul_mem _ _ ha
  · unfold spanIn
    exact Submodule.span_mono (Submodule.subset_span)

end Aux

section AuxB

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem exists_nat_mul_mem_closure_valuations {KT : IntermediateField k Ω} {F : MonomialFrame KT} (hF : F.IsMonomialFrame) {γ : ℝ}
    (hγ : γ ∈ divisibleValueGroup KT) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) * γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (F.valueCoord j)) := by
  have hs := hF.valueCoord_span γ hγ
  clear hγ
  induction hs using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1, one_pos, by simpa using AddSubgroup.subset_closure hx⟩
  | zero => exact ⟨1, one_pos, by simpa using (AddSubgroup.closure _).zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1, hx⟩ := hx
    obtain ⟨N2, h2, hy⟩ := hy
    refine ⟨N1 * N2, Nat.mul_pos h1 h2, ?_⟩
    have : ((N1 * N2 : ℕ) : ℝ) * (x + y) = (N2 : ℤ) • ((N1 : ℝ) * x) + (N1 : ℤ) • ((N2 : ℝ) * y) := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [this]
    exact add_mem (zsmul_mem hx _) (zsmul_mem hy _)
  | smul q x _ hx =>
    obtain ⟨N, hN, hx⟩ := hx
    refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, ?_⟩
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num q)
    push_cast at hq
    have : ((N * q.den : ℕ) : ℝ) * (q • x) = q.num • ((N : ℝ) * x) := by
      rw [Rat.smul_def, zsmul_eq_mul]
      calc ((N * q.den : ℕ) : ℝ) * ((q : ℝ) * x) = (N : ℝ) * x * ((q.den : ℝ) * (q : ℝ)) := by
            push_cast; ring
        _ = (q.num : ℝ) * ((N : ℝ) * x) := by rw [hq]; ring
    rw [this]
    exact zsmul_mem hx _

theorem nL_pos (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) : 0 < S.latticeIndex c := by
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  choose N hN hNx using fun i => exists_nat_mul_mem_closure_valuations hF (hc.isBaseChart.exponent_mem i)
  set P : ℕ := ∏ i, N i with hP
  have hPpos : 0 < P := Finset.prod_pos fun i _ => hN i
  have hmem : P ∈ {N : ℕ | 0 < N ∧ ∀ γ ∈ c.lattice, (N : ℝ) * γ ∈
      AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j))} := by
    refine ⟨hPpos, fun γ hγ => ?_⟩
    induction hγ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨q, hq⟩ : N i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have : (P : ℝ) * c.exponent i = (q : ℤ) • ((N i : ℝ) * c.exponent i) := by
        rw [hq, zsmul_eq_mul]; push_cast; ring
      rw [this]; exact zsmul_mem (hNx i) _
    | zero => simpa using (AddSubgroup.closure _).zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx
  unfold StrictHenselianSetting.latticeIndex
  exact (Nat.sInf_mem ⟨P, hmem⟩).1

theorem m'_pos (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) : 0 < S.kummerDegree c :=
  Nat.lcm_pos hS.rootDegree_pos (nL_pos S hS c hc)

theorem frameRank_pos (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) {M : ℝ} (hM : M ∈ divisibleValueGroup S.residueField) (hM0 : 0 < M) : 0 < S.frame.valueRank := by
  by_contra h
  have h0 : S.frame.valueRank = 0 := by omega
  have hs := hS.frame_standard.2.valueCoord_span M hM
  have : Set.range (fun i : Fin S.frame.valueRank => addValReal (S.frame.valueCoord i)) = ∅ := by
    rw [Set.range_eq_empty_iff]; rw [h0]; infer_instance
  rw [this, Submodule.span_empty, Submodule.mem_bot] at hs
  exact hM0.ne' hs

theorem prod_eq_prod_truncation_of_eq_one {M : Type*} [CommMonoid M] {e r' : ℕ} (h : r' ≤ e) (f : Fin e → M)
    (hf : ∀ i : Fin e, r' ≤ (i : ℕ) → f i = 1) :
    ∏ i, f i = ∏ i : Fin r', f ⟨i, lt_of_lt_of_le i.2 h⟩ := by
  classical
  let g : ℕ → M := fun i => if hi : i < e then f ⟨i, hi⟩ else 1
  have h1 : ∏ i, f i = ∏ i ∈ Finset.range e, g i := by
    rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun i _ => ?_; simp [g, i.2]
  have h2 : ∏ i : Fin r', f ⟨i, lt_of_lt_of_le i.2 h⟩ = ∏ i ∈ Finset.range r', g i := by
    rw [← Fin.prod_univ_eq_prod_range]; refine Finset.prod_congr rfl fun i _ => ?_
    simp [g, lt_of_lt_of_le i.2 h]
  rw [h1, h2, ← Finset.prod_range_mul_prod_Ico g h]
  rw [Finset.prod_eq_one (s := Finset.Ico r' e), mul_one]
  intro i hi
  rw [Finset.mem_Ico] at hi
  simp only [g, hi.2, dite_true]
  exact hf _ hi.1

end AuxB

section Core

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem localToGlobal_for_one_instance [CharZero k] (hA5 : ExistsGaloisStableBlowupOverChart.{u}) (hV1 : VeryGoodOfDataAtOneMaximalIdeal.{u})
    (D : Derivation k K K) (sX : ℕ) (AX : Fin sX → Subalgebra k K) (hX : IsCompleteModel k AX)
    (hs : IsSmoothModel k AX) (W : Model k K) (hWm : IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W) (hW : IsNormalVariety W)
    (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K) (hw : w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints)
    {Ω E : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K) (b : Fin Ch.numIdealGenerators → K) (fπ l : K)
    (hS : S.IsStandard) (hCh : Ch.IsValid) (hK : ∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x)
    (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R) (hSA : S.affineRing = A₀.map ι)
    (hwv : ∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a)
    (hb : ∀ j, b j ∈ A₀ ∧ (∀ R ∈ spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j))
    (hgen : ∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) →
      ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j)
    (hfπ0 : fπ ≠ 0) (hfπ : Ch.boundaryEquation = ι fπ)
    (hpullA : ∀ R ∈ spec A₀, pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = spanIn R {fπ})
    (hgenA : ∀ R ∈ spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l)
    (hDc : ∀ a : K, S.foliationDerivation (ι a) = ι (l * D a))
    (hB4 : NoetherianWithIntegralFractions S Ch → ExistsGoodModel S Ch) (hC : ChartsExist S Ch) :
    ∃ W₁ : Model k K, (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W₁ ∧
      ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧ IsVeryGood D (spaceOfAffineCharts AX) W₁ y₁ := by
  classical
  have : PerfectField k := PerfectField.ofCharZero
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k

  replace hB4 : ExistsGoodModel S Ch := hB4 (noetherianWithIntegralFractions_of_existsGaloisStableBlowupOverChart hA5 W hW β hβ w hw S Ch ι A₀ b hS hK hA₀ hAW hcen hSA hwv hb hgen)
  have hSp : IntersectionIsLocalizationOfNormalization S Ch := intersectionIsLocalizationOfNormalization_of_existsGaloisStableBlowupOverChart hA5 W hW β hβ w hw S Ch ι A₀ b hS hK hA₀ hAW hcen hSA hwv hb hgen hB4
  obtain ⟨Cq, c, s0, M, γT, hCq, hCM, hMB, hC4, hkap⟩ := hC
  obtain ⟨⟨Co, α, s, -, hH⟩, -, hxm, hωm, hVG⟩ := hB4 Cq hCq c s0 M γT hCM hMB hC4 hkap
  have hloc := hSp Cq hCq c s0 M γT hCM hMB hC4 hkap
  rw [hSA] at hH

  obtain ⟨J, hJ, hJβ, hy₁, hcent, R₀', hR₀'A, hdom'⟩ :=
    blowupLemma_in_extension hA5 W hW β hβ w hw A₀ hA₀ hAW hcen ι S.functionField hK hS.isAlgClosed hS.isAlgebraic b Ch.idealGenerators
      (fun j => ⟨(hb j).1, (hb j).2.2⟩) hgen (fun a => ‖S.residueEval a‖) hwv (S.kummerExtension c) (S.chartInterKummer c (S.scaleExponent s0 M)) Co
      (S.chartMonomialCoord c) α s hH
  set St := S.chartInterKummer c (S.scaleExponent s0 M) with hSt
  set y₁ : Subalgebra k K := St.comap ι with hy₁def
  refine ⟨normalizedBlowup W J, ⟨J, ⟨hJ, trivialGrading_isInvariantIdeal hJ, fun R hR => ?_⟩, rfl⟩, y₁, hy₁, hcent, ?_⟩
  · show pullback W β R ⊆ radical R (J R)
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_self hW hβ hR]; exact hJβ R hR

  have hW₁ : IsNormalVariety (normalizedBlowup W J) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hW hJ).1
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hX hs
  obtain ⟨J₀, -, -, hWeq, -⟩ := hWm
  have hR₀'W : R₀' ∈ normalizedBlowup (spaceOfAffineCharts AX) J₀ := hWeq ▸ hAW hR₀'A
  obtain ⟨R₀, hR₀X, -, -, -, -, -, -, hdom0⟩ := hR₀'W
  have hdomy : Dominates y₁ R₀ := dominates_trans hdom' hdom0
  have hl : IsLocalGeneratorAt k D R₀ l := hgenA R₀' hR₀'A R₀ hR₀X hdom0
  have hlocy : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra y₁ := isLocalSubalgebra_of_mem_isVariety (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) hW₁ hy₁
  have hR₀'Wv : R₀' ∈ W := hAW hR₀'A
  have hlocR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀' := isLocalSubalgebra_of_mem_isVariety (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) hW hR₀'Wv
  have hpull : pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) y₁ = spanIn y₁ {fπ} := by
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at hXv hR₀X hlocy hdomy]
    have h2 := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at (J := nonGoodLocusIdeal D (spaceOfAffineCharts AX)) hXv hR₀X hlocR hdom0
    rw [hpullA R₀' hR₀'A] at h2
    rw [← spanIn_spanIn hdom'.1 (nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀), ← h2, spanIn_spanIn hdom'.1]

  have hr : 0 < S.frame.valueRank := frameRank_pos S hS hCM.2.1 hCM.2.2.2.2.2.1
  have hm : 0 < S.kummerDegree c := m'_pos S hS c hMB.1
  haveI : Nonempty (Fin S.frame.valueRank ⊕ Fin S.numRoots) := ⟨Sum.inl ⟨0, hr⟩⟩
  have hre : ∀ i : Fin S.numRoots, (i : ℕ) < S.dim := fun i => lt_of_lt_of_le i.2 hS.numRoots_le
  have hroot : ∀ i : Fin S.numRoots, S.rootsAtCenter c (S.scaleExponent s0 M) (Sum.inr i) = S.scaledParam (S.scaleExponent s0 M) ⟨i, hre i⟩ :=
    fun i => by simp [StrictHenselianSetting.rootsAtCenter, hre i]
  have hρ : ∀ i, S.rootsAtCenter c (S.scaleExponent s0 M) i ^ S.kummerDegree c ∈ St ∧ S.rootsAtCenter c (S.scaleExponent s0 M) i ^ S.kummerDegree c ∈ S.functionField := by
    rintro (i | i)
    · exact hxm i
    · rw [hroot i]; exact hωm ⟨i, hre i⟩ i.2
  dsimp only [StrictHenselianSetting.HasGoodParametersAtCenter] at hVG
  obtain ⟨⟨u, hu0, huS, huiS, bx, hbx, hfpi⟩, hreg, hnon, hind, c0, hv4a, hv4b, hv4c⟩ := hVG
  let a : Fin S.frame.valueRank ⊕ Fin S.numRoots → ℕ := Sum.elim bx (fun i => Ch.boundaryExponent ⟨i, hre i⟩)
  have ha : ∀ i, 0 < a i := by
    rintro (i | i)
    · exact hbx i
    · exact hCh.boundaryEquation_eq_unit_mul.1 ⟨i, hre i⟩ i.2
  have hprod : ι fπ = u * ∏ i, S.rootsAtCenter c (S.scaleExponent s0 M) i ^ a i := by
    rw [← hfπ, hfpi, Fintype.prod_sum_type, mul_assoc]
    congr 2
    rw [prod_eq_prod_truncation_of_eq_one hS.numRoots_le]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hroot i]; rfl
    · intro i hi; rw [hCh.boundaryEquation_eq_unit_mul.2.1 i hi, pow_zero]
  exact veryGood_of_data_in_extension hV1 D (spaceOfAffineCharts AX) (normalizedBlowup W J) hW₁ ι S.functionField hK hS.isAlgClosed St hy₁ R₀ hR₀X hdomy l hl fπ hfπ0
    hpull S.foliationDerivation hDc (S.rootsAtCenter c (S.scaleExponent s0 M)) (S.kummerDegree c) hm hρ a ha c0 hloc ⟨u, hu0, huS, huiS, hprod⟩ hreg hnon
    hind hv4a hv4b hv4c

end Core

section Top

def VeryGoodCentreClaim : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S), S.IsStandard → Ch.IsValid → NoetherianWithIntegralFractions S Ch → ExistsGoodModel S Ch

def IntersectionIsLocalisedNormalisationClaim : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S), S.IsStandard → Ch.IsValid → IntersectionIsLocalizationOfNormalization S Ch

def AllLocalToGlobalClaims : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S), AllStatementsHold S Ch

theorem veryGoodCentreClaim_of_allLocalToGlobalClaims (h : AllLocalToGlobalClaims.{u}) : VeryGoodCentreClaim.{u} :=
  fun k Ω E _ _ _ _ _ _ S Ch hS hCh _ => (h k Ω E S Ch hS hCh).2.2.2.2.2.2.2.2.2.2.2

theorem existsFrameModelVeryGoodAtCentreNonGeneric_of_components (hBr : ExistsSettingForValuation.{u}) (hB4 : VeryGoodCentreClaim.{u}) (hC : ChartsExistClaim.{u})
    (hA5 : ExistsGaloisStableBlowupOverChart.{u}) (hV1 : VeryGoodOfDataAtOneMaximalIdeal.{u}) : ExistsFrameModelVeryGoodAtCentreNonGeneric.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwT hvg
  obtain ⟨Ω, E, _, _, _, _, _, S, Ch, ι, A₀, b, fπ, l, hS, hChOK, hK, hA₀, hAW, hcen, hSA, -, hwv, hb, hgen,
    -, hfπ0, hfπ, hpullA, hgenA, hDc, hT⟩ := hBr k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwT hvg
  exact localToGlobal_for_one_instance hA5 hV1 D sX AX hX hs W hWm hWv β hβ w hw S Ch ι A₀ b fπ l hS hChOK hK hA₀ hAW hcen hSA hwv
    hb hgen hfπ0 hfπ hpullA hgenA hDc (hB4 k Ω E S Ch hS hChOK)
    (hC k Ω E S Ch hS hChOK hT)

theorem existsFrameModelVeryGoodAtCentreNonGeneric_of_allLocalToGlobalClaims (hBr : ExistsSettingForValuation.{u}) (hB : AllLocalToGlobalClaims.{u}) (hC : ChartsExistClaim.{u})
    (hA5 : ExistsGaloisStableBlowupOverChart.{u}) (hV1 : VeryGoodOfDataAtOneMaximalIdeal.{u}) : ExistsFrameModelVeryGoodAtCentreNonGeneric.{u} :=
  existsFrameModelVeryGoodAtCentreNonGeneric_of_components hBr (veryGoodCentreClaim_of_allLocalToGlobalClaims hB) hC hA5 hV1

def BridgeAtGenericPoint : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
    ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K), IsCompleteModel k AX → IsSmoothModel k AX →
    ∀ W : Model k K, IsPrincipalizingBlowupModel D (spaceOfAffineCharts AX) W →
    ∀ (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β),
      IsCosupportedIn W β (pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX))) →
    ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints, w.R = ⊤ → IsVeryGood D (spaceOfAffineCharts AX) W w.R →
      ∃ (Ω E : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (_ : Field E)
        (_ : Algebra k E) (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K)
        (b : Fin Ch.numIdealGenerators → K) (fπ l : K),
        S.IsStandard ∧ Ch.IsValid ∧

        (∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x) ∧

        IsAffineChart A₀ ∧ spec A₀ ⊆ W ∧ (∃ R ∈ spec A₀, w.HasCenter R) ∧ S.affineRing = A₀.map ι ∧

        S.localRing = w.R.map ι ∧

        (∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a) ∧

        (∀ j, b j ∈ A₀ ∧ (∀ R ∈ spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j)) ∧
        (∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) →
          ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j) ∧

        fπ ∈ A₀ ∧ fπ ≠ 0 ∧ Ch.boundaryEquation = ι fπ ∧
        (∀ R ∈ spec A₀, pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R = spanIn R {fπ}) ∧

        (∀ R ∈ spec A₀, ∀ R₀ ∈ spaceOfAffineCharts AX, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) ∧
        (∀ a : K, S.foliationDerivation (ι a) = ι (l * D a)) ∧

        (S.ParamResiduesZeroAndResidueDerivationNeZero → ∀ Q : ℝ → Local.ThickTowers.RequirementRules S.extendedTower, (∀ γ, (Q γ).IsAdmissible S.frame) → Local.BoundedCase.GammaOnlyAtLevelZero Q →
          ∃ c : TowerChart S.frame S.extendedTower, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup S.residueField ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧
            c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Local.BoundedCase.maxFrameCoeff S.frame S.residueDerivation)) (Local.BoundedCase.maxFrameCoeff S.frame S.residueDerivation) ∧
            ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
              (∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks,
                (θ h : Ω) = S.frame.valuePow (-γ) * derivationToFun S.residueDerivation (h : Ω) / Local.BoundedCase.maxFrameCoeff S.frame S.residueDerivation) ∧
              Local.ThickTowers.IsGoodLogDerivation c θ)

theorem existsFrameModelVeryGoodAtCentreGeneric_of_components (hBr : BridgeAtGenericPoint.{u}) (hB4 : VeryGoodCentreClaim.{u}) (hC : ChartsExistClaim.{u})
    (hA5 : ExistsGaloisStableBlowupOverChart.{u}) (hV1 : VeryGoodOfDataAtOneMaximalIdeal.{u}) : ExistsFrameModelVeryGoodAtCentreGeneric.{u} := by
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwT hvg
  obtain ⟨Ω, E, _, _, _, _, _, S, Ch, ι, A₀, b, fπ, l, hS, hChOK, hK, hA₀, hAW, hcen, hSA, -, hwv, hb, hgen,
    -, hfπ0, hfπ, hpullA, hgenA, hDc, hT⟩ := hBr k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwT hvg
  exact localToGlobal_for_one_instance hA5 hV1 D sX AX hX hs W hWm hWv β hβ w hw S Ch ι A₀ b fπ l hS hChOK hK hA₀ hAW hcen hSA hwv
    hb hgen hfπ0 hfπ hpullA hgenA hDc (hB4 k Ω E S Ch hS hChOK)
    (hC k Ω E S Ch hS hChOK hT)

theorem existsFrameModelVeryGoodAtCentre_of_components (hBr : ExistsSettingForValuation.{u}) (hBrW : BridgeAtGenericPoint.{u}) (hB4 : VeryGoodCentreClaim.{u})
    (hC : ChartsExistClaim.{u}) (hA5 : ExistsGaloisStableBlowupOverChart.{u}) (hV1 : VeryGoodOfDataAtOneMaximalIdeal.{u}) : ExistsFrameModelVeryGoodAtCentre.{u} :=
  existsFrameModelVeryGoodAtCentre_of_generic_nonGeneric (existsFrameModelVeryGoodAtCentreGeneric_of_components hBrW hB4 hC hA5 hV1) (existsFrameModelVeryGoodAtCentreNonGeneric_of_components hBr hB4 hC hA5 hV1)

end Top

end Foliation.Curves.LocalToGlobal
