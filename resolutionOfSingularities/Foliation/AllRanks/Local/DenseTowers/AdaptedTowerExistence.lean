import Foliation.AllRanks.Local.Statement.ValuativeDerivations
import Foliation.AllRanks.Local.DenseTowers.StrongGoodChartTieCase
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerExists
import Foliation.CodimOne.CurvesInputs.EtaDecreaseExport
import Foliation.CodimOne.Local.DerivationLinearPartNilpotent
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
namespace Foliation.AllRanks.Local.DenseTowers end Foliation.AllRanks.Local.DenseTowers

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.GoodLocus

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.DenseTowers.adaptedTowerExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.ExistsChartRescalingDerivation K F := by
  intro hStd D hDD φ hφ hlt
  classical
  have : CharZero k := hStd.1.1
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).mp inferInstance
  have hC := chartFacts_of_std K F hStd
  have hO := omegaFacts_of_std K F hStd
  have hCD := chartDerivedFacts_of_std K F hStd
  have hF : F.IsMonomialFrame := hStd.2
  obtain ⟨A, hAd, hAφ, hi⟩ := DenseTowers.exists_adaptedTower_of_phi_lt hStd D hDD φ hφ hlt
  have hS := DenseTowers.AdaptedTowerData.standingFacts_toCyclicBlockSetting hStd hC hO D A
  have hiJ : A.tieLength - 1 < A.tower.numBlocks := by have := A.tieLength_le; omega
  refine ⟨A.tower, A.tieLength, hiJ, A.τ, A.maxThick, hi, ?_, A.hτ, ?_⟩
  · intro b hb
    have hq : A.tower.blockLen b = 1 := A.tie_blockLength_eq_one b hb
    refine ⟨hq, ?_⟩
    have h0 : 0 < A.tower.blockLen b := by omega
    have hy : A.tower.generator b ⟨0, h0⟩ ∈ K := A.tie_mem_baseField ⟨b, ⟨0, h0⟩⟩ hb
    rw [← y_eq_singletonBlockElem (T := A.tower) b.2 hq ⟨0, h0⟩]
    exact hy
  intro Dsh hDsh e₀ he₀ η₁ hη₁ Q hQ hind
  subst hAφ
  have hT : A.tower.IsBlockTower F := A.maxThick.1
  have hTh : A.tower.IsThick F := A.maxThick.2.1

  obtain ⟨R1, hR1, η₀, hη, -, hltη, -⟩ := exists_chart_eta_lt hStd hC.exists_chart_meeting_requirements A.tower hT hTh hη₁
  obtain ⟨Sk, hSk⟩ := hR1.isBaseChart.residueField_fg
  set S : Finset Ω := Finset.univ.image R1.normalizedCoord with hSdef
  set es : Finset ℝ := Finset.univ.image R1.exponent with hesdef
  set cs : Finset Ω := Sk ∪ Finset.univ.image F.residueCoord with hcsdef
  have hSO : (↑S : Set Ω) ⊆ normLeOneIn (A.tower.stageField F A.tower.numBlocks) := by
    intro x hx
    simp only [hSdef, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ((hC.truncations_regularLocal A.tower hT R1 hR1).2 A.tower.numBlocks le_rfl).1 (R1.u_mem_R p p.1.2)
  have hes : ∀ e ∈ es, e ∈ divisibleValueGroup K := by
    intro e he
    simp only [hesdef, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    exact hR1.isBaseChart.exponent_mem i
  have hcs : (↑cs : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro x hx
    apply hR1.isBaseChart.residueField_le
    show x ∈ R1.residueField
    rw [hSk]
    simp only [hcsdef, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range, Finset.mem_coe] at hx
    rcases hx with hx | ⟨j, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  let Q' : ℝ → RequirementRules A.tower := fun γ => (Q γ).union (CodimOne.CurvesInputs.staticChartRules A.tower S es cs)
  have hQ' : ∀ γ, (Q' γ).IsAdmissible F := fun γ =>
    RequirementRules.union_isAdmissible (hQ γ) (CodimOne.CurvesInputs.staticChartRules_isAdmissible S es cs hSO hes hcs)
  have hind' : ∀ γ γ' j, 1 ≤ j → (Q' γ).required j = (Q' γ').required j ∧ (Q' γ).latticeExponents j = (Q' γ').latticeExponents j ∧
      (Q' γ).maxIdealExponents j = (Q' γ').maxIdealExponents j ∧ (Q' γ).residueConstants j = (Q' γ').residueConstants j := by
    intro γ γ' j hj
    obtain ⟨h1, h2, h3, h4⟩ := hind γ γ' j hj
    simp only [Q', RequirementRules.union, h1, h2, h3, h4, and_self]

  obtain ⟨R, γ, ⟨hR, hγΓ, hγL, -, hγ2, hmeet, ⟨V, hV, hVgood⟩, -, hcase1⟩,
      R0, η₀', Dlow, Dp, g, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hphiDp, -, -, hkill, -, -, -, -, hiff, ha, hb⟩ :=
    DenseTowers.strongGoodChartConclusion_of_tieLength_pos hStd hC hO hCD A hAd hS hi Dsh hDsh e₀ he₀ Q' hQ' hind'

  obtain ⟨hSR, hesR, hcsR⟩ := CodimOne.CurvesInputs.subset_of_staticChartRules_meets (RequirementRules.meets_union_right hmeet)
  have hu : ∀ p, R1.normalizedCoord p ∈ R.stageRing A.tower.numBlocks := fun p => hSR (by simp [hSdef])
  have hLat : R1.lattice ≤ R.lattice := by
    show AddSubgroup.closure (Set.range R1.exponent) ≤ R.lattice
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hesR _ (by simp [hesdef])
  have hkap : R1.residueField ≤ R.residueField := by
    rw [hSk, IntermediateField.adjoin_le_iff]
    rintro x (⟨j, rfl⟩ | hx)
    · exact hcsR (by simp [hcsdef])
    · exact hcsR (by simp [hcsdef, hx])
  have hρ := (hC.lattice_change_of_chart A.tower hT hTh R1 R hR1 hR hu hLat hkap).1
  have heta : R.totalGap < ((η₁ : ℝ) : EReal) := by
    refine lt_of_le_of_lt (CodimOne.CurvesInputs.chart_eta_le_of_rho_le R1 R hρ) ?_
    rw [hη]
    exact EReal.coe_lt_coe_iff.2 hltη

  have hnoc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hφ'L, θ, hθ, hθLam, hθm, hθnil, -⟩ := ha hi hcon
    have hv1 : ∀ a : A.tower.stageField F A.tower.numBlocks, (a : Ω) ∈ frameFieldAlgClosure F → θ a = 0 := by
      intro a ha0
      have hL : frameFieldAlgClosure F ≤ A.tower.stageField F (A.tieLength - 1) :=
        (hO.tower_basic_facts.2.2.2.1 A.tower hT 0 (A.tieLength - 1) (Nat.zero_le _)).1
      apply Subtype.ext
      rw [hθ a, (hkill hi).1 a (hL ha0), mul_zero]
      rfl
    have hv2 : 0 ≤ derivationOrderOn (A.tower.stageField F A.tower.numBlocks) (fun h => ((θ h : A.tower.stageField F A.tower.numBlocks) : Ω)) := by
      have hfun : (fun h : A.tower.stageField F A.tower.numBlocks => ((θ h : A.tower.stageField F A.tower.numBlocks) : Ω)) =
          fun h : A.tower.stageField F A.tower.numBlocks => (fun z => F.valuePow (-A.φ') * Dp z) (h : Ω) := funext fun h => hθ h
      rw [hfun]
      have hγ' : -A.φ' ∈ divisibleValueGroup K := neg_mem (mem_divisibleValueGroup_of_mem_lat' R hR hφ'L)
      have h1 : DerivationOrderGeOn (fun z => Dp z) Set.univ A.φ' := coe_le_phi_iff_derivationOrderGeOn.mp (le_of_eq hphiDp.symm)
      have h2 := DerivationOrderGeOn.mul_left (r := -A.φ') (F.valuePow (-A.φ'))
        (le_of_eq (by rw [Curves.Local.ThickTowers.norm_eq_exp_addValReal (hF.valuePow_ne_zero _ hγ'), hF.addValReal_valuePow _ hγ'])) h1
      have h3 : DerivationOrderGeOn (fun z => F.valuePow (-A.φ') * Dp z) ((A.tower.stageField F A.tower.numBlocks : IntermediateField k Ω) : Set Ω) 0 :=
        (h2.subset (Set.subset_univ _)).mono (by linarith)
      have h4 := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := A.tower.stageField F A.tower.numBlocks) (θ := fun z => F.valuePow (-A.φ') * Dp z) (c := 0)
        (by simp)).mpr h3
      exact_mod_cast h4
    have hv3 : ∀ s : A.tower.stageField F A.tower.numBlocks, (s : Ω) ∈ R.stageRing A.tower.numBlocks → ‖((θ s : A.tower.stageField F A.tower.numBlocks) : Ω)‖ < 1 :=
      fun s hs => (hθm s hs).2
    obtain ⟨N, hN⟩ := CodimOne.Local.derivationLinearPart_nilpotent k Ω K F hStd A.tower hT hTh R hR θ hθLam hv1 hv2 hv3
    obtain ⟨s, hs, hsn⟩ := hθnil N
    exact hsn (hN s hs)

  have hγne : γ ≠ A.φ := fun h => by
    obtain ⟨p, hp, hc⟩ := (hiff hi).1 h
    exact hc (hnoc p hp)
  obtain ⟨hγgt, hgap, -⟩ := (hcase1 hi).resolve_left hγne
  obtain ⟨-, pw, hpw, θ, -, -, s, hs, -, hs1, hs2, hs3⟩ := hb hi hnoc
  refine ⟨R, γ, hR, RequirementRules.meets_union_left hmeet, heta, hγΓ, hγL, hγgt, hγ2, V, hVgood.1, hV, ?_⟩
  intro t
  refine ⟨hgap hiJ t, ?_⟩
  have hq1 : A.tower.blockLen ⟨A.tieLength - 1, hiJ⟩ = 1 := A.tie_blockLength_eq_one _ (Nat.sub_lt hi Nat.one_pos)
  have key : ∀ p : A.tower.Index, p.1.val + 1 = A.tieLength → p = ⟨⟨A.tieLength - 1, hiJ⟩, t⟩ := by
    rintro ⟨b, tb⟩ hp
    have hb' : b = ⟨A.tieLength - 1, hiJ⟩ := Fin.ext (Nat.eq_sub_of_add_eq hp)
    subst hb'
    have : tb = t := Fin.ext (by
      have h1 : tb.val < 1 := lt_of_lt_of_eq tb.2 hq1
      have h2 : t.val < 1 := lt_of_lt_of_eq t.2 hq1
      exact (Nat.lt_one_iff.mp h1).trans (Nat.lt_one_iff.mp h2).symm)
    subst this
    rfl
  rw [key pw hpw] at hs
  refine ⟨s, hs, ?_⟩
  rw [hV s]
  exact ⟨hs1, hs2, hs3⟩

end Foliation.AllRanks.Local.GoodLocus
