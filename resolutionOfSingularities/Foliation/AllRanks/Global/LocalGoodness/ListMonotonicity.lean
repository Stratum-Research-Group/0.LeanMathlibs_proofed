import Foliation.AllRanks.Global.LocalGoodness.ChangeOfTrivialization
import Foliation.AllRanks.Global.LocalGoodness.DominationMonotonicity
import Foliation.AllRanks.Global.LocalGoodness.DominationKummerFields

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem toEFamily_append {K : IntermediateField k E} {t1 t2 : ℕ} (a : Fin t1 → K) (b : Fin t2 → K) :
    toEFamily (Fin.append a b) = Fin.append (toEFamily a) (toEFamily b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [toEFamily]
  · simp [toEFamily]

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem goodStar_of_finEtale_cover (hg2 : GoodStarEtaleDescent K F X π) (hLoc : TsharpLocalToGlobal K F) (hS : FoliationSetting K F X π)
    {V : Model k K} (hpi : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g})
    (N : InvariantIdeals.EtaleNeighborhood K V) {C' Cc : Subalgebra k E}
    (hadm : InvariantIdeals.IsAdmissibleCover N.etaleRing C' (piGens K X π N.piece)) (hfgA : N.etaleRing.FG)
    (hKC : ∀ x ∈ K, x ∈ InvariantIdeals.fractionFieldIn C') (hPC : piGens K X π N.piece ⊆ C')
    (hCcn : IsIntegrallyClosed Cc) (hle : C' ≤ Cc) (hfe : KummerCharts.IsFiniteEtaleOver hle)
    (hGc : InvariantIdeals.IsFoliationGoodProjective K F Cc (piGens K X π N.piece)) :
    InvariantIdeals.IsFoliationGoodProjective K F C' (piGens K X π N.piece) := by
  have : CharZero k := hS.2.1
  have het : InvariantIdeals.IsEtaleOver C' Cc := ⟨hle, hfe.2⟩
  obtain ⟨-, hloc⟩ := hg2 hS V hpi N _ _ hadm hCcn het
  obtain ⟨hfree, hpg2⟩ := hloc hGc.1 hGc.2.2
  letI := KummerCharts.algebraOfLE hle
  haveI : Module.Finite C' Cc := hfe.1
  haveI : Algebra.IsIntegral C' Cc := Algebra.IsIntegral.of_finite _ _
  have hover : ∀ Q : Ideal C', Q.IsPrime →
      ∃ Qc : Ideal Cc, Qc.IsPrime ∧ Qc.comap (algebraMap C' Cc) = Q := by
    intro Q hQ
    haveI := hQ
    obtain ⟨Qc, -, hQc, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal Cc) (by
      intro x hx
      have hx0 := (Ideal.mem_bot).1 (Ideal.mem_comap.1 hx)
      have : x = 0 := Subtype.ext (congrArg (fun y : Cc => (y : E)) hx0)
      rw [this]; exact Q.zero_mem)
    exact ⟨Qc, hQc, hc⟩
  have hfg := (InvariantIdeals.admissibleCover_fg_integrallyClosed hfgA hadm).1
  obtain ⟨hproj, hfin⟩ := hLoc hS.2.1 hS.2.2.2.1 _ _ hfg hKC hPC (by
    intro Q hQ
    obtain ⟨Qc, hQc, hc⟩ := hover Q hQ
    obtain ⟨g, hgQ, hfr, hfn⟩ := hfree Qc hQc
    refine ⟨g, fun hgQ' => hgQ (hle g.2) ?_, hfr, hfn⟩
    rw [← hc] at hgQ'
    exact hgQ')
  refine ⟨hproj, hfin, ?_⟩
  intro μ hμ
  obtain ⟨Qc, hQc, hc⟩ := hover _ (valuationCenterIdeal_isPrime _ _ μ hμ.2.1)
  refine hpg2 μ hμ ⟨Qc, hQc, fun a ha => ?_⟩
  constructor
  · rintro ⟨ha', hq⟩
    have : (⟨a, ha⟩ : C') ∈ Qc.comap (algebraMap C' Cc) := hq
    rw [hc] at this
    exact this
  · intro hm
    have : (⟨a, ha⟩ : C') ∈ Qc.comap (algebraMap C' Cc) := by rw [hc]; exact hm
    exact ⟨hle ha, this⟩

theorem dominationChartStep_of_finerCover_etaleDescent_kummerData (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π)
    (hKD : TrivializedAffineKummerData K F X π) (hLoc : TsharpLocalToGlobal K F) : ListDominationOnChart K F X π := by
  intro hS ff V La La' hL hL' A h h' hAh hAh' hdom hG
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  choose M hM c hspan hdiv using hdom
  obtain ⟨u, hu, hfield⟩ :=
    kummerField_le_of_dominatingEquations K F X π hS ff V La La' hL hL' A h h' hAh hAh' M c hM hspan hdiv
  have hpi := pull_principal_of_isFrameOpen_of_isNormalVariety hS.2.2.2.2.1 ff hL.1
  let N := identityEtaleNbhd (V := V) hAh.1 hAh.2.1
  have hPA : piGens K X π A ⊆ Statement.mapToExtension K A := piGens_subset K X π A
  have hD := hKD hS ff V La A h hL hAh
  have hD' := hKD hS ff V La' A h' hL' hAh'
  have huE : ∀ a, toEFamily u a ≠ 0 ∧ toEFamily u a ∈ Statement.mapToExtension K A ∧ (toEFamily u a)⁻¹ ∈ Statement.mapToExtension K A := by
    intro a
    obtain ⟨hua, hu0, huinv, -⟩ := hu a
    refine ⟨?_, Subalgebra.mem_map.2 ⟨_, hua, rfl⟩, Subalgebra.mem_map.2 ⟨_, huinv, ?_⟩⟩
    · simpa [toEFamily] using hu0
    · simp [toEFamily]

  have hDa : KummerCharts.IsKummerDatum K (Statement.mapToExtension K A) (InvariantIdeals.boundaryIdeal (Statement.mapToExtension K A) (piGens K X π A)) (toEFamily ff.equations) ff.rootDegree
      (toEFamily (Fin.append h' u)) (Fin.append La'.order (fun a => La.order a * M a)) := by
    rw [toEFamily_append]
    refine KummerCharts.isKummerDatum_change_list hD' _ _ ?_ ?_ ?_
    · intro j
      refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]; exact (hL'.2 b).2.2
      · simp only [Fin.append_right]; exact Nat.mul_pos (hL.2 a).2.2 (hM a)
    · intro j
      refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]; exact hD'.equation_mem_ne_zero b
      · simp only [Fin.append_right]; exact ⟨(u a).2, (huE a).1⟩
    · intro p hp hpZ j
      refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]; exact (hD'.isUnit_localizationAt_of_not_le p hp hpZ).2 b
      · simp only [Fin.append_right]
        exact ⟨KummerCharts.mem_localizationAt_of_mem _ p hp (huE a).2.1, KummerCharts.mem_localizationAt_of_mem _ p hp (huE a).2.2⟩
  have hroots : KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h' u)) (Fin.append La'.order (fun a => La.order a * M a)) =
      KummerCharts.kummerRoots (toEFamily ff.equations) ff.rootDegree (toEFamily h') La'.order ∪ {x | ∃ a, x ^ (La.order a * M a) = toEFamily u a} := by
    rw [toEFamily_append, KummerCharts.kummerRoots_append]
  have hSfin : {x : E | ∃ a, x ^ (La.order a * M a) = toEFamily u a}.Finite := by
    refine (KummerCharts.kummerRoots_finite K _ _ _ _ (fun i => (hDa.frame_mem_ne_zero i).1) (fun a => (hDa.equation_mem_ne_zero a).1) hDa.rootDegree_pos
      hDa.equationOrder_pos).subset ?_
    rw [hroots]; exact Set.subset_union_right
  obtain ⟨h1, hfe1⟩ := KummerCharts.isFiniteEtaleOver_kummerChart_adjoin_roots_of_units K (Statement.mapToExtension K A) _ (toEFamily ff.equations) ff.rootDegree (toEFamily h') La'.order
    (toEFamily (Fin.append h' u)) (Fin.append La'.order (fun a => La.order a * M a)) hD' _ hSfin hroots (by
      rintro x ⟨a, ha⟩
      exact ⟨_, Nat.mul_pos (hL.2 a).2.2 (hM a), toEFamily u a, (huE a).2.1, (huE a).2.2, (huE a).1, ha⟩)

  have hle0 : frameKummerChart ff A La h ≤
      KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h' u))
        (Fin.append La'.order (fun a => La.order a * M a)) :=
    fun x hx => ⟨hx.1, hfield hx.2⟩
  have hfr : InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h) ≤ InvariantIdeals.fractionFieldIn
      (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append h' u))
        (Fin.append La'.order (fun a => La.order a * M a))) :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (hle0 hx)
  have hadm0 := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h) La.order hD hPA
  have hadm1 := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree (toEFamily h') La'.order hD' hPA
  have hadmC := KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) (toEFamily ff.equations) ff.rootDegree _ _ hDa hPA

  obtain ⟨hGc, -⟩ := hg1 hS V hpi N _ _ hadm0 hadmC hfr hG

  have hAC : Statement.mapToExtension K A ≤ frameKummerChart ff A La' h' := KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A)
  have hKC : ∀ x ∈ K, x ∈ InvariantIdeals.fractionFieldIn (frameKummerChart ff A La' h') := by
    intro x hx
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hD'.exists_eq_div x hx
    exact div_mem (IntermediateField.subset_adjoin _ _ (hAC ha)) (IntermediateField.subset_adjoin _ _ (hAC hb))
  exact goodStar_of_finEtale_cover hg2 hLoc hS hpi N hadm1 hD'.fg hKC (piGens_subset_frameKummerChart ff A La' h')
    (KummerCharts.kummerChart_isIntegrallyClosed K (Statement.mapToExtension K A) _ _ _ _) h1 hfe1 hGc

theorem listedPieceOfDominates_of_goodStar_kummerData (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π)
    (hKD : TrivializedAffineKummerData K F X π) (hLoc : TsharpLocalToGlobal K F) : ListedPieceOfDominates K F X π :=
  isListedPiece_of_dominates_of_chart K F X π (dominationChartStep_of_finerCover_etaleDescent_kummerData hg1 hg2 hKD hLoc)
    (isListedPiece_of_goodStar_cover K F X π hg0 hKD (goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal hg1 hg2 hKD hLoc))

theorem listedPieceOfListLE_of_goodStar_kummerData (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π)
    (hKD : TrivializedAffineKummerData K F X π) (hLoc : TsharpLocalToGlobal K F) : ListedPieceOfListLE K F X π :=
  isListedPiece_of_leOn_of_chart K F X π (dominationChartStep_of_finerCover_etaleDescent_kummerData hg1 hg2 hKD hLoc)
    (isListedPiece_of_goodStar_cover K F X π hg0 hKD (goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal hg1 hg2 hKD hLoc))

end Foliation.AllRanks.Global.LocalGoodness
