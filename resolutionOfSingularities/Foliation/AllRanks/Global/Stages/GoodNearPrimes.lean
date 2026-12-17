import Foliation.AllRanks.Global.Stages.GoodnessDownEtale
import Foliation.AllRanks.Global.Stages.TangentChartCombinationInputs
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ne_zero_of_not_mem_idealSet' {B : Subalgebra k E} {Q : Ideal B} {x : E} (hx : x ∉ idealSet Q) : x ≠ 0 := by
  rintro rfl
  exact hx ⟨0, Q.zero_mem, rfl⟩

theorem mul_not_mem_idealSet' {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {x y : E} (hxB : x ∈ B) (hyB : y ∈ B)
    (hx : x ∉ idealSet Q) (hy : y ∉ idealSet Q) : x * y ∉ idealSet Q := by
  rintro ⟨z, hz, hzv⟩
  have e : z = ⟨x, hxB⟩ * ⟨y, hyB⟩ := Subtype.ext hzv
  rw [e] at hz
  rcases hQ.mem_or_mem hz with h1 | h1
  · exact hx ⟨_, h1, rfl⟩
  · exact hy ⟨_, h1, rfl⟩

theorem fracE_autImage_awayE (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {C : Subalgebra k E}
    (hC : ∀ a : K, (a : E) ∈ fracE C) (s : E) : ∀ a : K, (a : E) ∈ fracE (awayE (autImage K σ C) s) := by
  intro a
  obtain ⟨p, hp, q, hq, hq0, e⟩ := hC a
  have hfix : σ (a : E) = (a : E) := σ.commutes a
  refine ⟨σ p, subalgebra_le_awayE _ s (apply_mem_autImage K σ hp), σ q, subalgebra_le_awayE _ s (apply_mem_autImage K σ hq),
    fun h0 => hq0 (σ.injective (by rw [h0, map_zero])), ?_⟩
  rw [← map_div₀, ← e, hfix]

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem goodNearPrimesPassesToEtaleCharts_goodPP1 : GoodNearPrimesPassesToEtaleCharts (k := k) (E := E) goodFnOfIsGood := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hgood B hEt Q hQ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  obtain ⟨-, hXv, hπ, -, -, -, -, -, -, -⟩ := id hcov
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hW := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl
  have hOX : ∀ B' : Subalgebra k E, IsEtaleChart K ((sys S.length).charts K) B' →
      ∀ Q' : Ideal B', Q'.IsPrime → ∃ R ∈ X, LiesOverPoint K B' Q' R := fun B' hB' =>
    exists_liesOver_base_of_isOpenIn_model hW B'
      (etaleChartPrimesLieOverPoints _ hk hk0 hE K hKE F X π V Y CS hcov P hP (S.coarseSpace S.length) (sys S.length) hsys hW B' hB')
  have hBX := hOX B hEt
  obtain ⟨hBN, hBK, hloc⟩ := hEt
  obtain ⟨c, σ, B'', Q'', hQ'', hBB, hσB, hB''N, hcap, hetB, hetσ⟩ := hloc Q hQ
  set Ca : Subalgebra k E := ((sys S.length).charts K).chart c with hCa
  have hCaEt : IsEtaleChart K ((sys S.length).charts K) Ca := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys c

  set Qs : Ideal (autImage K σ Ca) := Q''.comap (Subalgebra.inclusion hσB) with hQs
  have hQsP : Qs.IsPrime := Ideal.comap_isPrime _ _
  set Qa : Ideal Ca := Qs.comap (smapRingHom K σ Ca) with hQa
  have hQaP : Qa.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hgCa, hgQ, hGg⟩ := hgood c Qa hQaP
  set s : E := σ g with hsdef
  have hsσ : s ∈ autImage K σ Ca := apply_mem_autImage K σ hgCa
  have hsB : s ∈ B'' := hσB hsσ
  have hsQ : s ∉ idealSet Q'' := by
    rintro ⟨z, hz, hzv⟩
    apply hgQ
    refine ⟨⟨g, hgCa⟩, ?_, rfl⟩
    show (⟨s, hsB⟩ : B'') ∈ Q''
    have e : z = ⟨s, hsB⟩ := Subtype.ext hzv
    rw [← e]; exact hz
  have hs0 : s ≠ 0 := ne_zero_of_not_mem_idealSet' hsQ

  have hG2 : goodFnOfIsGood K F X π (awayE (autImage K σ Ca) s) := by
    rw [hsdef, ← autImage_awayE]; exact goodPP1_autImage K F X π σ _ hGg

  obtain ⟨-, g1, hg1B, hg1Q, het1⟩ := hetB
  obtain ⟨-, g2, hg2B, hg2Q, het2⟩ := hetσ
  have hg10 : g1 ≠ 0 := ne_zero_of_not_mem_idealSet' hg1Q
  have hg20 : g2 ≠ 0 := ne_zero_of_not_mem_idealSet' hg2Q
  set t : E := g2 * s with htdef
  have htB : t ∈ B'' := B''.mul_mem hg2B hsB
  have htQ : t ∉ idealSet Q'' := mul_not_mem_idealSet' hQ'' hg2B hsB hg2Q hsQ
  have ht0 : t ≠ 0 := ne_zero_of_not_mem_idealSet' htQ
  set u : E := t * g1 with hudef
  have huB : u ∈ B'' := B''.mul_mem htB hg1B
  have huQ : u ∉ idealSet Q'' := mul_not_mem_idealSet' hQ'' htB hg1B htQ hg1Q
  have hu0 : u ≠ 0 := ne_zero_of_not_mem_idealSet' huQ
  set Cc : Subalgebra k E := awayE B'' u with hCcdef
  have hetC2 : IsEtaleOver (awayE (autImage K σ Ca) s) Cc := by
    have e1 := CentreLocus.isEtaleOver_awayE_awayE het2 hsσ hs0
    rw [← InitialCharts.awayE_mul_eq_awayE_awayE B'' hg2B hsB hg20 hs0] at e1
    exact isEtaleOver_awayE_mul htB hg1B ht0 hg10 e1
  have hetBC : IsEtaleOver B Cc := by
    have e1 := isEtaleOver_awayE_mul hg1B htB hg10 ht0 het1
    rwa [mul_comm g1 t] at e1
  have hCcN : IsNormalDomE Cc := CentreLocus.isNormalDomE_awayE hB''N huB hu0

  have hC2N : IsNormalDomE (awayE (autImage K σ Ca) s) :=
    CentreLocus.isNormalDomE_awayE (isNormalDomE_autImage K σ hCaEt.1) hsσ hs0
  have hC2K : ∀ a : K, (a : E) ∈ fracE (awayE (autImage K σ Ca) s) := fracE_autImage_awayE K σ hCaEt.2.1 s
  have hC2Et : IsEtaleChart K ((sys S.length).charts K) (awayE (autImage K σ Ca) s) :=
    CentreLocus.isEtaleChart_of_isEtaleOver K ((sys S.length).charts K) c σ hC2N hC2K (isEtaleOver_awayE _ s hsσ hs0)

  have hGc : goodFnOfIsGood K F X π Cc :=
    goodPP1_of_etale_le K F hKE X π hXv hπ hC2N.1 (mem_of_isIntegral_of_isNormalDomE hC2N) (le_fracE_of_forall_mem_fracE K hC2K) (hOX _ hC2Et)
      hetC2 hG2

  have huQ' : (⟨u, huB⟩ : B'') ∉ Q'' := fun hm => huQ ⟨_, hm, rfl⟩
  letI : Algebra B'' Cc := (Subalgebra.inclusion (subalgebra_le_awayE B'' u)).toRingHom.toAlgebra
  have hpa := InvariantIdeals.isPrime_map_awayIn Q'' hQ'' huB hu0 huQ'
  let Q3 : Ideal Cc := Ideal.map (algebraMap B'' Cc) Q''
  have hQ3P : Q3.IsPrime := hpa.1
  obtain ⟨h, hhB, hhQ, hGood⟩ := exists_goodPP1_awayE_of_etale K F hKE X π hXv hπ hBN.1 (le_fracE_of_forall_mem_fracE K hBK) hBX hCcN hetBC hGc Q3 hQ3P
  refine ⟨h, hhB, ?_, hGood⟩
  rw [← hcap]
  rintro ⟨⟨z, hz, hzv⟩, -⟩
  apply hhQ (subalgebra_le_awayE B'' u (hBB hhB))
  have e : z = ⟨h, hBB hhB⟩ := Subtype.ext hzv
  have hm := Ideal.mem_map_of_mem (algebraMap B'' Cc) hz
  rw [e] at hm
  exact hm

theorem finalPointsHaveGoodEtaleCharts_goodPP1_of_quotientChartAtZ (hKM : QuotientChartAtZ (k := k) (E := E) goodFnOfIsGood) :
    FinalPointsHaveGoodEtaleCharts (k := k) (E := E) goodFnOfIsGood :=
  finalPointsHaveGoodEtaleCharts_goodPP1_of_quotientChartAtZ_of_goodNearPrimesPassesToEtaleCharts hKM goodNearPrimesPassesToEtaleCharts_goodPP1

end Foliation.AllRanks.Global.Stages
