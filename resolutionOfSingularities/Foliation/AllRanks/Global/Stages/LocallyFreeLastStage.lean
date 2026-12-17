import Foliation.AllRanks.Global.Stages.FinalChartsGoodFromStageAction
import Foliation.AllRanks.Global.Stages.BasisCompletionModPrime
import Foliation.AllRanks.Global.Stages.ContactsNearFinishedPoint
import Foliation.AllRanks.Global.Stages.LogarithmicFreeSpan

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem finalChartsHaveStageActionTangent : FinalChartsHaveStageActionTangent (k := k) (E := E) := by
  classical
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hfin a Q hQ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hEt := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys a
  obtain ⟨-, hXv, hπ, hVm, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨hbase, hbV, hadm, hgood, -, hAB, hnB, -⟩ := hcs ((sys S.length).pair a)
  obtain ⟨hPair, hPA, hpiI, θ, hθTB, hδθ, hθspan⟩ := hP ((sys S.length).pair a)
  letI := algebraOfLe (P.base_le ((sys S.length).pair a))
  have hS := hsys.1 a
  have hRker : ((sys S.length).datum a).Δ.ideal ≤ RingHom.ker ((sys S.length).datum a).π := hS.2.2.2.2.2.2.1
  have hR : ∀ f ∈ ((sys S.length).datum a).Δ.ideal, ((sys S.length).datum a).π f = 0 := fun f hf => hRker hf

  have hKA := le_fracE_of_toE_chart_le K _ hbase _ hadm.1
  have hnormA := mem_of_isIntegral_of_isNormalDomE hadm.2.1
  have hρ : ρ = Module.finrank K F := by
    refine rank_eq_finrank_foliation K hKE F X π (CS.admissibleCover ((sys S.length).pair a)) hadm.2.1.1 hnormA hKA (fun f hf => hf.1)
      hgood.1 θ hθTB hθspan (fun c hc => ?_)
    apply hPair.linearIndependent
    intro x
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← hc x x.2]
    push_cast
    exact Finset.sum_congr rfl fun a' _ => by rw [hδθ a' x]
  subst hρ

  have hπC0 : ∀ m, ((sys S.length).datum a).π m ∈ (sys S.length).chart K a :=
    fun m => self_le_normE _ (Algebra.subset_adjoin ⟨m, rfl⟩)
  let πC : ((sys S.length).datum a).M →+* (sys S.length).chart K a := ((sys S.length).datum a).π.codRestrict _ hπC0
  let q : Ideal ((sys S.length).datum a).M := Q.comap πC
  haveI hq : q.IsPrime := Ideal.IsPrime.comap πC
  have hkerq : RingHom.ker ((sys S.length).datum a).π ≤ q := by
    intro m hm
    show πC m ∈ Q
    have : πC m = 0 := Subtype.ext hm
    rw [this]; exact Q.zero_mem
  have hfq := hfin a q hq hkerq

  obtain ⟨x, Y0, u, hu, hxR, hY0, hηker⟩ := exists_contacts_near_finished_point (P.δ ((sys S.length).pair a))
    (P.structConst ((sys S.length).pair a)) (P.logIdeal ((sys S.length).pair a)) (P.generators ((sys S.length).pair a))
    (CS.chart ((sys S.length).pair a)).val.toRingHom hPair Subtype.val_injective (P.polyAction ((sys S.length).pair a)) hPA
    ((sys S.length).datum a) hS q hq hkerq hfq

  obtain ⟨hr, -⟩ := hS.2.1
  obtain ⟨Y', η, U, hU, hY', hηx, hdec⟩ := exists_splitting_near_prime ((sys S.length).datum a).Δ q hr x Y0 u hu hY0
  have hU0 : ((sys S.length).datum a).π U ≠ 0 := fun h => hU (hkerq h)

  have hKD : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range ((sys S.length).datum a).π)) := by
    intro z hz
    obtain ⟨p, hp, q', hq', -, e⟩ := hEt.2.1 ⟨z, hz⟩
    rw [show z = ((⟨z, hz⟩ : K) : E) from rfl, e]
    exact (InvariantIdeals.fractionFieldIn _).div_mem (Algebra.mem_inf.1 hp).2 (Algebra.mem_inf.1 hq').2
  have hts := fun j => exists_induced_derivation_of_stage K hKE (P.base_le ((sys S.length).pair a)) (P.δ ((sys S.length).pair a)) θ hδθ
    (P.polyAction ((sys S.length).pair a)) hPA (P.logIdeal ((sys S.length).pair a)) (P.generators ((sys S.length).pair a)) ((sys S.length).datum a) hS hKD hKA
    (η j) (hηker (η j) (hηx j))
  choose t ht htθ using hts
  have htF : ∀ j, t j ∈ Statement.RationalCharts.extendedFoliation K F := by
    intro j
    obtain ⟨c, hc⟩ := htθ j
    rw [hc]
    exact Submodule.sum_mem _ fun a' _ => Submodule.smul_mem _ _ (hθTB a').1

  have hg : ((sys S.length).datum a).π U ∈ (sys S.length).chart K a := hπC0 U
  have hgQ : ((sys S.length).datum a).π U ∉ idealSet Q := by
    rintro ⟨y, hyQ, hy⟩
    apply hU
    show πC U ∈ Q
    have : πC U = y := Subtype.ext hy.symm
    rw [this]; exact hyQ
  have hC0C : (sys S.length).chart K a ≤ awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U) :=
    fun z hz => Algebra.subset_adjoin (Or.inl hz)
  haveI : IsNoetherianRing ((sys S.length).datum a).M := hS.1.1
  have hk' : ∀ r : k, algebraMap k E r ∈ Set.range ((sys S.length).datum a).π := by
    intro r
    refine ⟨((sys S.length).datum a).σ0 (MvPolynomial.C (algebraMap k (CS.admissibleCover ((sys S.length).pair a)) r)), ?_⟩
    have h := congrArg (fun g => g (MvPolynomial.C (algebraMap k (CS.admissibleCover ((sys S.length).pair a)) r))) hS.2.2.2.2.2.1
    simp only [RingHom.comp_apply] at h
    rw [h]
    simp
    rfl
  have htC0 : ∀ j, ∀ c ∈ (sys S.length).chart K a, t j c ∈ (sys S.length).chart K a := fun j c hc =>
    seidenbergNormalizationStable hk0 ((sys S.length).datum a).π hk' (t j) (fun m => ⟨_, (ht j m).symm⟩) c hc
  have htC : ∀ j, ∀ c ∈ awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U),
      t j c ∈ awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U) := fun j =>
    derivation_mem_awayE_of_preserves _ hg (t j) (htC0 j)

  have hBc := pairBaseChart_le_chart hP hsys a
  have hKB : K ≤ InvariantIdeals.fractionFieldIn (CS.chart ((sys S.length).pair a)) := hKA.trans (InvariantIdeals.fractionFieldIn_le_of_le hAB)
  obtain ⟨-, -, -, -, -, -, -, -, hpin, -⟩ := hsys
  have hspan : Statement.RationalCharts.extendedFoliation K F ≤ Submodule.span E (Set.range t) := by
    refine Submodule.span_le.2 ?_
    rintro θ' ⟨D', hD', hθ'⟩
    obtain ⟨m, hmB, hm0, hmT⟩ := exists_smul_extension_mem_foliationLogDerivationExtensions K hKE F (CS.chart ((sys S.length).pair a))
      (idealOnChart K X π (CS.chart ((sys S.length).pair a))) hnB.1 hKB (fun f hf => hf.1) D' hD' θ' hθ'
    have hmTB := mem_TB_of_mem_foliationLogDerivationExtensions K F X π _ _ hmT
    obtain ⟨Th, hTh, hThR⟩ := hpin a _ hmTB
    have hmem := mem_span_stage_derivations K hKE F ((sys S.length).datum a) hR hKD x hxR Y' η t U hU0 ht hdec _ Th hTh hThR
    have e : θ' = m⁻¹ • (m • θ') := by rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ hmem
  haveI := module_finite_of_le_fracE_normal_chart K hKE F _ hadm.2.1.1 hnormA hKA
  obtain ⟨D', θ'', -, -, -, hind'', hFE''⟩ := InvariantIdeals.exists_extension_basis K hKE F
  have hrkFE : Module.finrank E (Statement.RationalCharts.extendedFoliation K F) = Module.finrank K F := by
    rw [hFE'', finrank_span_eq_card hind'', Fintype.card_fin]
  have hspanEq : Submodule.span E (Set.range t) = Statement.RationalCharts.extendedFoliation K F :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact htF j)) hspan
  have hind : LinearIndependent E t := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    show _ = Module.finrank E (Submodule.span E (Set.range t))
    rw [hspanEq, hrkFE, Fintype.card_fin]

  have hAC : CS.admissibleCover ((sys S.length).pair a) ≤ awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U) :=
    (hAB.trans hBc).trans hC0C
  have hAX := exists_liesOver_of_toE_chart_le K X π V _ hbV hVm (CS.admissibleCover ((sys S.length).pair a)) hadm.1
  have hlog : ∀ j, ∀ z ∈ idealOnChart K X π (awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U)),
      t j z ∈ idealOnChart K X π (awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U)) := by
    intro j
    refine derivation_mapsTo_idealOnChart_of_le K X π hXv hπ _ _ hAC hAX (t j) (htC j) ?_
    rw [← hpiI]
    exact stage_derivation_mapsTo_span (P.base_le ((sys S.length).pair a)) (P.polyAction ((sys S.length).pair a)) (P.logIdeal ((sys S.length).pair a))
      (P.generators ((sys S.length).pair a)) ((sys S.length).datum a) hS _ (fun m => hC0C (hπC0 m)) (η j) (t j) (ht j)
  have hKC : K ≤ InvariantIdeals.fractionFieldIn (awayE ((sys S.length).chart K a) (((sys S.length).datum a).π U)) :=
    hKB.trans (InvariantIdeals.fractionFieldIn_le_of_le (hBc.trans hC0C))
  obtain ⟨T₁, hle, hfree, hfinT, hrk, hext⟩ :=
    exists_free_le_tsharp_of_linearIndependent K hKE F X π _ hKC t htF htC hind hlog
  refine ⟨((sys S.length).datum a).π U, hg, hgQ, T₁, hle, hfree, hfinT, hrk, ?_⟩
  refine ⟨x, Y', η, t, U, 1, hxR, fun i => hR _ (hxR i), fun i i' => by rw [pow_one]; exact hY' i i', hηx, hU0,
    Algebra.subset_adjoin (Or.inr rfl), fun m => hC0C (hπC0 m), fun h => ?_, ht, hext⟩
  obtain ⟨d, hd⟩ := hdec h
  exact ⟨1, d, hd⟩

end Foliation.AllRanks.Global.Stages
