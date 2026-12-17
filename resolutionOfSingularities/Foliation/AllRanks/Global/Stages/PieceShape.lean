import Foliation.AllRanks.Global.Stages.ZigzagRingCoreStatement
import Foliation.AllRanks.Global.Stages.ZigzagNextAssembly
import Foliation.AllRanks.Global.Stages.NormalizationRootChartBasics
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.Stages.InvariantMaximum
import Foliation.AllRanks.Global.Stages.ChartIdealsGlueOfDescent
import Foliation.AllRanks.Global.Stages.NextSystemPieceFacts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Glue

variable (K : IntermediateField k E)

theorem isPieceWith_rootChart_basicOpen {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) (w N : ℕ)
    (j : Subalgebra k E → Set E) (a : sys.ι) {A' : Type u} [CommRing A'] (Dn : StageDatum E A' n) (ph t : E)
    (hp : IsPieceWith K sys v w N j a Dn ph t) :
    ∃ g ∈ sys.chart K a, g ≠ 0 ∧ ph ∈ j (awayE (sys.chart K a) g) ∧ ph ≠ 0 ∧ t ^ (w * N) = ph ∧
      stageDatumChart k Dn = rootChart (awayE (sys.chart K a) g) (j (awayE (sys.chart K a) g)) ph t := by
  obtain ⟨h, hh, Dh, -, hk⟩ := hp
  refine ⟨(sys.datum a).π h, NextSystem.mem_normE_adjoin_range _ h, hh, ?_⟩
  rcases hk with ⟨ci, -, -, -, -, hph0, Dt, D1, π1, -, -, -, -, htp, -, hj, hch⟩ |
      ⟨hph, ht, -, D1, π1, -, -, -, -, hj, hch⟩
  · exact ⟨hj, hph0, htp, hch⟩
  · subst hph; subst ht
    exact ⟨hj, one_ne_zero, one_pow _, hch⟩

theorem zigzag_ok_left' {T : Type u} [CommRing T] {D D' : PointedDatum.{u, u} T} (h : MoveZigzag D D') : D.IsDatumWithIdealInKer := by
  cases h with
  | refl _ hD => exact hD
  | head hD _ _ => exact hD

end Glue

theorem piecesJoinOverFibreProduct_of_ringCore (Good : CoverGoodness k E) (hCore : PiecesJoinOverFibreProductRingLevel k E) : PiecesJoinOverFibreProduct Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx w N hw hN hcov he hJs a a' c1 c1' Dn Dn' hc1 hc1' ph t ph' t'
    hp hp' hst hst' σ P'' hP''
  obtain ⟨hk, hk0, hE, hKE, hCP, hPres, hsys, -, hmax, -, hStepJ, -⟩ := hctx
  have hI : IsIdealSheaf K (sys.charts K) j := hStepJ.1
  have hEtC : IsEtaleChart K (sys.charts K) (sys.chart K a) := CoarseIdeal.isEtaleChart_constructedChart K hk hCP hPres hsys a
  have hEtC' : IsEtaleChart K (sys.charts K) (sys.chart K a') := CoarseIdeal.isEtaleChart_constructedChart K hk hCP hPres hsys a'
  have hSC : IsSystemChart K (sys.charts K) (sys.chart K a) := isSystemChart_member K (sys.charts K) a
  have hSC' : IsSystemChart K (sys.charts K) (sys.chart K a') := isSystemChart_member K (sys.charts K) a'
  have hEtsC' : IsEtaleChart K (sys.charts K) (autImage K σ (sys.chart K a')) :=
    CentreLocus.isEtaleChart_autImage_chart K (sys.charts K) a' hEtC'.1 hEtC'.2.1 σ
  have hSsC' : IsSystemChart K (sys.charts K) (autImage K σ (sys.chart K a')) := IsSystemChart.autImage K hSC' σ
  obtain ⟨g, hgC, hg0, hphj, hph0, htp, hch⟩ := isPieceWith_rootChart_basicOpen K sys v w N j a Dn ph t hp
  obtain ⟨g', hgC', hg0', hphj', hph0', htp', hch'⟩ := isPieceWith_rootChart_basicOpen K sys v w N j a' Dn' ph' t' hp'
  have hjg : j (awayE (sys.chart K a) g) = spanIn (awayE (sys.chart K a) g) (j (sys.chart K a)) :=
    hI.2.1.1 _ hEtC hSC g hgC hg0
  have hjg' : j (awayE (sys.chart K a') g') = spanIn (awayE (sys.chart K a') g') (j (sys.chart K a')) :=
    hI.2.1.1 _ hEtC' hSC' g' hgC' hg0'
  rw [hjg] at hphj hch
  rw [hjg'] at hphj' hch'
  obtain ⟨⟨IC, hIC⟩, -⟩ := hI.1 _ hEtC hSC
  obtain ⟨⟨IC', hIC'⟩, -⟩ := hI.1 _ hEtC' hSC'
  have hjC : j (sys.chart K a) ⊆ sys.chart K a := by rw [hIC]; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hjC' : j (sys.chart K a') ⊆ sys.chart K a' := by rw [hIC']; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hpos : 0 < w * N := Nat.mul_pos hw hN

  have hCA : sys.chart K a ≤ awayE (sys.chart K a) g := NextSystem.le_awayE _ g
  have hAN : awayE (sys.chart K a) g ≤ stageDatumChart k Dn := by rw [hch]; exact base_le_rootChart _ _ _ _
  have hAN' : awayE (sys.chart K a') g' ≤ stageDatumChart k Dn' := by rw [hch']; exact base_le_rootChart _ _ _ _
  have hCN' : sys.chart K a' ≤ stageDatumChart k Dn' := le_trans (NextSystem.le_awayE _ g') hAN'
  have hle : fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ ≤ fibreProductNormalization K (stageDatumChart k Dn) (stageDatumChart k Dn') σ := by
    apply normE_mono
    apply Algebra.adjoin_mono
    apply Set.union_subset_union
    · exact fun x hx => hAN (hCA hx)
    · exact fun x hx => Subalgebra.map_mono hCN' hx
  have := hP''
  have hP0 : (P''.comap (Subalgebra.inclusion hle)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨-, -, B'', Q'', hQ'', hFB, hB''n, hQP, hEtB, hEtB', h, h', hz⟩ :=
    hsys.2.2.2.2.1 a a' σ _ hP0
  rw [CentreLocus.idealSet_comap hle P''] at hQP
  have hglue : spanIn (locE B'' Q'') (j (sys.chart K a)) =
      spanIn (locE B'' Q'') (σ '' j (sys.chart K a')) := by
    have := hI.2.1.2 _ _ hEtC hEtsC' hSC hSsC' B'' Q'' hQ'' hB''n hEtB hEtB'
    rwa [hI.2.2 σ _ hEtC' hSC'] at this
  obtain ⟨B0, Q0, hQ0, hF0, ψ, hψ, B1, Q1, hQ1, hB, hQ, hNc, hNc', hla, hU⟩ :=
    hCore hk hk0 hE K hKE σ (sys.chart K a) (sys.chart K a') hEtC.1 hEtC'.1 hEtC.2.1 hEtC'.2.1 B'' Q'' hQ'' hFB
      hB''n hEtB hEtB' (j (sys.chart K a)) (j (sys.chart K a')) g g' ph t ph' t' (w * N) hpos hgC hg0 hgC' hg0'
      hjC hjC' hphj hph0 htp hphj' hph0' htp' hglue (stageDatumChart k Dn) (stageDatumChart k Dn') hch hch' P'' hP'' hQP.symm
  have hm0 : ∀ m, (RingHom.id E) ((sys.datum a).π m) ∈ fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ :=
    fun m => le_fibreProductNormalization K _ _ σ (NextSystem.mem_normE_adjoin_range _ m)
  have hm0' : ∀ m, (σ.toAlgHom.toRingHom) ((sys.datum a').π m) ∈ fibreProductNormalization K (sys.chart K a) (sys.chart K a') σ :=
    fun m => autImage_le_fibreProductNormalization K _ _ σ (mem_autImage_of_mem K σ _ (NextSystem.mem_normE_adjoin_range _ m))
  have h0 : ∀ m, (RingHom.id E) ((sys.datum a).π m) ∈ B0 := fun m => hF0 (hm0 m)
  have h0' : ∀ m, (σ.toAlgHom.toRingHom) ((sys.datum a').π m) ∈ B0 := fun m => hF0 (hm0' m)
  have := hQ''
  have := hQ0
  have := hQ1

  have hz0 : MoveZigzag (stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0) (stageDatumPointed (sys.datum a') σ.toAlgHom.toRingHom B0 h0' Q0) := by
    have z : MoveZigzag ((stageDatumPointed (sys.datum a) (RingHom.id E) B'' h Q'').mapTarget ψ)
        ((stageDatumPointed (sys.datum a') σ.toAlgHom.toRingHom B'' h' Q'').mapTarget ψ) := zigzag_mapTarget ψ hz
    rwa [stageDatumPointed_mapTarget (sys.datum a) (RingHom.id E) B'' B0 h h0 Q'' Q0 ψ (fun m => hψ _ (hm0 m)),
      stageDatumPointed_mapTarget (sys.datum a') σ.toAlgHom.toRingHom B'' B0 h' h0' Q'' Q0 ψ (fun m => hψ _ (hm0' m))] at z

  have hJA : spanIn (awayE (sys.chart K a) g) (j (sys.chart K a)) ⊆ awayE (sys.chart K a) g :=
    Foliation.AllRanks.Global.Stages.spanIn_subset_subalgebra_of_subset (fun x hx => hCA (hjC hx))
  have hphA : ph ∈ awayE (sys.chart K a) g := hJA hphj
  have htB1 : t ∈ B1 := hNc (by rw [hch]; exact root_mem_rootChart _ _ _ _ (w * N) hpos htp hphA)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hph0 (by rw [← htp, zero_pow (Nat.pos_iff_ne_zero.mp hpos)])
  refine ⟨B0, Q0, hQ0, h0, h0', hz0, B1, Q1, hQ1, hB, hQ, htB1, ht0, hla, ?_, fun U hU' => hU U hU'⟩

  obtain ⟨Js, -, hJsP, hjJs⟩ := hJs a
  set D0 := stageDatumPointed (sys.datum a) (RingHom.id E) B0 h0 Q0 with hD0
  have hOk : D0.IsDatumWithIdealInKer := zigzag_ok_left' hz0
  have hker : ∀ x, D0.π x = 0 → x ∈ D0.pointIdeal := by
    intro x hx
    show D0.π x ∈ IsLocalRing.maximalIdeal _
    rw [hx]; exact Ideal.zero_mem _
  have hq : D0.pointIdeal.IsPrime := Ideal.comap_isPrime _ _
  have hkerπ : RingHom.ker (sys.datum a).π ≤ D0.pointIdeal := by
    intro x hx
    apply hker
    show algebraMap B0 (Localization.AtPrime Q0) ⟨(sys.datum a).π x, h0 x⟩ = 0
    have : (⟨(sys.datum a).π x, h0 x⟩ : B0) = 0 := Subtype.ext (RingHom.mem_ker.mp hx)
    rw [this, _root_.map_zero]
  have hR : (sys.datum a).Δ.ideal ≤ D0.pointIdeal := fun x hx => hker x (RingHom.mem_ker.mp (hOk.2 hx))
  have hnl : ¬ ((sys.datum a).Δ.ideal ≤ D0.pointIdeal ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt D0.pointIdeal)) :=
    fun hc => not_invariantLexLt_of_invariantLexLe (hmax.2 a D0.pointIdeal hq hkerπ) hc.2
  have hJsq := hJsP D0.pointIdeal hq hnl
  have hCB1 : sys.chart K a ≤ B1 := fun x hx => hNc (hAN (hCA hx))
  have hAB1 : awayE (sys.chart K a) g ≤ B1 := fun x hx => hNc (hAN hx)
  have hdiv : ∀ x ∈ spanIn (awayE (sys.chart K a) g) (j (sys.chart K a)), x / ph ∈ B1 := by
    intro x hx
    apply hNc
    rw [hch]
    exact div_mem_rootChart _ _ ph t hJA hphA hx
  have key := idealOnClass_map_eq_span_piece n v N B0 B1 Q0 Q1 D0 (sys.datum a).π h0 (fun m => rfl) Js (sys.chart K a) hB hQ
    (j (sys.chart K a)) (spanIn (awayE (sys.chart K a) g) (j (sys.chart K a))) hjJs hCB1
    (fun x hx => hCB1 (hjC hx)) (awayE (sys.chart K a) g) rfl hAB1 ph hphj (hAB1 hphA) hdiv hph0 rfl
    (fun hv => hJsq.1 ⟨hR, hv⟩) (fun hv => hJsq.2 (fun hc => hv hc.2))
  rw [key]
  have hsub : (⟨ph, hAB1 hphA⟩ : B1) = ⟨t, htB1⟩ ^ (w * N) :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact htp.symm)
  rw [hsub, _root_.map_pow]

end Foliation.AllRanks.Global.Stages

end
