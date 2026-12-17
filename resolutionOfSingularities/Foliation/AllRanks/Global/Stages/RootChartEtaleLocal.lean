import Foliation.AllRanks.Global.Stages.RootChartNormalFiniteType
import Foliation.AllRanks.Global.Stages.LiesOverOfIntegralClosure
import Foliation.AllRanks.Global.Stages.NextChartFractionsProved
import Foliation.AllRanks.Global.Stages.FibreEtaleNextStage
import Foliation.AllRanks.Global.Stages.FibrePrimeOverCentres
import Foliation.AllRanks.Global.Stages.IdealDescentAutomorphisms
import Foliation.AllRanks.Global.Stages.NextPairStep

noncomputable section

namespace Foliation.AllRanks.Global.Stages

section

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_isWit_autImage (K : IntermediateField k E) (CS : ChartFamily k E) (σ : E ≃ₐ[K] E) (C0 : Subalgebra k E)
    (h : ∀ Q0 : Ideal C0, Q0.IsPrime → ∃ c τ B'' Q'', Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS C0 Q0 c τ B'' Q'') :
    ∀ Q : Ideal (autImage K σ C0), Q.IsPrime → ∃ c τ B'' Q'', Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS (autImage K σ C0) Q c τ B'' Q'' := by
  intro Q hQ
  let φ : C0 →ₐ[k] autImage K σ C0 :=
    ((σ.toAlgHom.restrictScalars k).comp C0.val).codRestrict (autImage K σ C0) (fun b => ⟨b, b.2, rfl⟩)
  obtain ⟨c, τ, B'', Q'', w⟩ := h (Q.comap φ) (Ideal.comap_isPrime φ Q)
  have w' := Foliation.AllRanks.Global.Stages.IdealDescent.isWit_autImage CS σ w
  have hp : idealSet (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ (Q.comap φ)) = idealSet Q := by
    rw [Foliation.AllRanks.Global.Stages.IdealDescent.idealSet_autImageIdeal]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨φ y, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hyC, hyz⟩ := Subalgebra.mem_map.1 z.2
      refine ⟨y, ⟨⟨y, hyC⟩, ?_, rfl⟩, hyz⟩
      show φ ⟨y, hyC⟩ ∈ Q
      have : φ ⟨y, hyC⟩ = z := Subtype.ext hyz
      rw [this]; exact hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := w'
  exact ⟨c, σ * τ, autImage K σ B'', Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q'', h1, h2, h3, h4, h5.trans hp, h6, h7⟩

set_option maxHeartbeats 1600000 in

theorem rootChartEtaleLocalClause_basicOpen (Good : CoverGoodness k E) (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n)
    (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K)
    (hctx : StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c) (sys' : StageSystem K CS n)
    (hb : ConstructedNextSystem K P X π Yi sys v j e c sys')
    (a0 : sys.ι) {g0 : E} (hg0 : g0 ∈ sys.chart K a0) (hg00 : g0 ≠ 0)
    (hEt0 : IsEtaleChart K (sys.charts K) (awayE (sys.chart K a0) g0))
    {ph : E} (hph : ph ∈ j (awayE (sys.chart K a0) g0)) (hph0 : ph ≠ 0) {s : E} (hs : s ^ e = ph) :
    ∀ Q : Ideal (rootChart (awayE (sys.chart K a0) g0) (j (awayE (sys.chart K a0) g0)) ph s), Q.IsPrime →
      ∃ c' σ B'' Q'', Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K (sys'.charts K)
        (rootChart (awayE (sys.chart K a0) g0) (j (awayE (sys.chart K a0) g0)) ph s) Q c' σ B'' Q'' := by
  have hOldE := stageChartsAreEtaleCharts Good K F X π V Y CS P Yi sys v j e N' c hctx
  have hZ' := nextLocalRingsFromIntegralClosure_holds Good K F X π V Y CS P Yi sys v j e N' c hctx sys' hb
  have hNbl := normalizedBlowupPointsNormal_holds Good K F X π V Y CS P Yi sys v j e N' c hctx
  have hNF := newChartFractionFieldFinite_holds Good K F X π V Y CS P Yi sys v j e N' c hctx sys' hb
  obtain ⟨hk, h0, hE, hKE, hCP, -, hsys, hW, -, -, hj, -, hc, -⟩ := hctx
  have := hk
  have := h0
  set B0 := awayE (sys.chart K a0) g0 with hB0
  set C := rootChart B0 (j B0) ph s with hCdef
  intro Q hQ
  have hSy0 : IsSystemChart K (sys.charts K) B0 := isSystemChart_awayE_member K (sys.charts K) a0 hg0 hg00
  have he : 0 < e := by
    obtain ⟨w, N, hw, hN, -, he, -⟩ := hj.2
    rw [he]
    exact Nat.mul_pos hw hN
  have hIdl := hj.1
  obtain ⟨I0, hI0⟩ := (hIdl.1 B0 hEt0 hSy0).1
  have hJB : j B0 ⊆ B0 := by rw [hI0]; rintro _ ⟨y, -, rfl⟩; exact y.2
  have hjB := hIdl.2.1.1 (sys.chart K a0) (hOldE a0) (isSystemChart_member K (sys.charts K) a0) g0 hg0 hg00
  have hjA : j (sys.chart K a0) ⊆ sys.chart K a0 := by
    obtain ⟨I, hI⟩ := (hIdl.1 _ (hOldE a0) (isSystemChart_member K (sys.charts K) a0)).1
    rw [hI]; rintro _ ⟨y, -, rfl⟩; exact y.2
  have hX : IsNormalVariety X := hCP.2.1
  obtain ⟨W, ⟨J', hJ'X, -, hWeq, -⟩, hYW⟩ := hW
  have hWv : IsNormalVariety W := by
    rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ'X).1
  have hYv : Yi.Nonempty → IsNormalVariety Yi := fun hne => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).openVar (↥K) Yi W hWv hYW hne

  obtain ⟨R1, hR1, hlo⟩ := liesOverPoint_local K (N' := N') hYv hc.1 (sys.chart K a0) B0 C
    (j (sys.chart K a0)) (j B0) ph s g0 rfl hEt0.2.1 hJB hjB hph hph0 rfl
    (fun p hp => hsys.2.1.1 a0 p hp) (fun p hp R hR hlo => hc.2.2.2.2 a0 p hp R hR hlo) Q hQ

  obtain ⟨c', Q', hQ', hlo'⟩ := hb.2.2.1 R1 hR1

  have hsep : ∀ (B : Subalgebra k E) (Q : Ideal B), Q.IsPrime → ∀ R ∈ Yi, ∀ R' ∈ Yi,
      LiesOverPoint K B Q R → LiesOverPoint K B Q R' → R = R' :=
    fun B Q hQ R hR R' hR' h1 h2 => liesOver_unique_of_isVariety K hWv hYW.1 hQ hR hR' h1 h2
  have hFin := finiteDimensional_rootChart_fraction K hKE B0 hEt0.1.1 hEt0.2.1 (j B0) ph s
  have hzC : ∃ M : Ideal (integralClosureIn K R1 (IntermediateField.adjoin k (C : Set E))), M.IsMaximal ∧
      locE C Q = locE (integralClosureIn K R1 (IntermediateField.adjoin k (C : Set E))) M := by
    refine exists_maximal_locE_eq_locE_integralClosure C (isIntClosedInFracE_rootChart _ _ _ _) Q hQ (Statement.mapToExtension K R1) ?_ hlo
      (rootChart_fractionsOfIntegralClosure_at_prime K Yi c hc.2.1 (sys.chart K a0) hg0 hg00 (j (sys.chart K a0)) (j B0)
        hjA hjB hph hph0 C rfl hsep (fun Q hQ => hsys.2.1.1 a0 Q hQ) (hsys.2.2.2.2.2.1 a0)
        (hc.2.2.2.2 a0) hFin.1 Q hQ R1 hR1 hlo)
    rintro _ ⟨x, -, rfl⟩
    exact hFin.1 x
  obtain ⟨M, hM, hMe⟩ := hzC
  obtain ⟨M', hM', hMe'⟩ := hZ' c' Q' hQ' R1 hR1 hlo'
  obtain ⟨inst, hic, hfr⟩ := hNbl R1 hR1
  obtain ⟨hK2, hF2⟩ := hNF c'

  obtain ⟨σ, P'', hP'', hPQ, -⟩ := @existsFibrePrimeOverCentres k E _ _ _ h0 hE K hKE R1 inst hic hfr C (sys'.chart K c')
    hFin.1 hK2 hFin.2 hF2 Q Q' hQ hQ' M M' hM hM' hMe hMe'

  obtain ⟨a1, g1, hg1, hg10, hEt1, hSy1, ph', hph', hph'0, s', hs', heq1⟩ := hb.1 c'
  have hNfib : ∀ {A A' : Subalgebra k E} (τ : E ≃ₐ[K] E), A.FG → A'.FG → IsNormalDomE (fibreProductNormalization K A A' τ) :=
    fun τ hA hA' => ⟨normE_fg _ (adjoin_union_fg hA (hA'.map _)), isIntClosedInFracE_normE _⟩
  have hIH : ∀ P : Ideal (fibreProductNormalization K B0 (awayE (sys.chart K a1) g1) σ), P.IsPrime →
      IsEtaleOverAt B0 (fibreProductNormalization K B0 (awayE (sys.chart K a1) g1) σ) (idealSet P) ∧
      IsEtaleOverAt (autImage K σ (awayE (sys.chart K a1) g1)) (fibreProductNormalization K B0 (awayE (sys.chart K a1) g1) σ) (idealSet P) :=
    fun P hP => isEtaleOverAt_fibreProductNormalization_awayE K _ _ σ hg0 hg1 hg00 hg10
      (fun P0 hP0 => ⟨(hsys.2.2.2.2.1 a0 a1 σ P0 hP0).1, (hsys.2.2.2.2.1 a0 a1 σ P0 hP0).2.1⟩) P hP
  have hspan : spanIn (fibreProductNormalization K B0 (awayE (sys.chart K a1) g1) σ) (j B0) =
      spanIn (fibreProductNormalization K B0 (awayE (sys.chart K a1) g1) σ) (σ '' j (awayE (sys.chart K a1) g1)) := by
    apply spanIn_eq_of_locE_maximal
    intro M hMx
    obtain ⟨hE1, hE2⟩ := hIH M hMx.isPrime
    have hσB1 : IsEtaleChart K (sys.charts K) (autImage K σ (awayE (sys.chart K a1) g1)) := by
      refine isEtaleChart_of_isEtaleOver K (sys.charts K) (isNormalDomE_autImage K σ hEt1.1)
        (field_mem_fracE_autImage K σ hEt1.2.1) a1 σ ?_
      rw [autImage_awayE_eq]
      exact isEtaleOver_awayE _ _ (apply_mem_autImage_of_mem K σ hg1) ((map_ne_zero σ).2 hg10)
    rw [← hIdl.2.2 σ _ hEt1 hSy1]
    exact hIdl.2.1.2 _ _ hEt0 hσB1 hSy0 (IsSystemChart.autImage K hSy1 σ) _ M hMx.isPrime
      (hNfib σ hEt0.1.1 hEt1.1.1) hE1 hE2
  obtain ⟨I1, hI1⟩ := (hIdl.1 _ hEt1 hSy1).1
  have hRn0 : IsNormalDomE C := isNormalDomE_rootChart hEt0.1.1 I0 hI0 he hs hph
  have hRn1 : IsNormalDomE (rootChart (awayE (sys.chart K a1) g1) (j (awayE (sys.chart K a1) g1)) ph' s') :=
    isNormalDomE_rootChart hEt1.1.1 I1 hI1 he hs' hph'
  have hEtF := rootChartFibreEtale_of_rootChartEtaleBaseChange rootChartEtaleBaseChange adjoinUnitRootEtaleNormal k E K _ _ σ _ _ ph ph' s s' e
    hEt0.1 hEt1.1 ⟨I0, hI0⟩ ⟨I1, hI1⟩ hph hph0 hph' hph'0 he hs hs'
    (hNfib σ hEt0.1.1 hEt1.1.1) hRn0 hRn1 hIH hspan
  rw [← heq1] at hEtF hRn1
  obtain ⟨hEa, hEb⟩ := hEtF P'' hP''
  refine ⟨c', σ, fibreProductNormalization K C (sys'.chart K c') σ, P'', hP'', ?_, ?_, hNfib σ hRn0.1 hRn1.1, hPQ, hEa, hEb⟩
  · exact fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  · exact fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))

end

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem rootChartEtaleLocalClause (Good : CoverGoodness k E) : RootChartEtaleLocalClause Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb B hB hSB ph hph hph0 s hs
  obtain ⟨a0, σ0, g0, hg0, hg00, hBeq0⟩ := hSB
  have hBeq : B = autImage K σ0 (awayE (sys.chart K a0) g0) := hBeq0
  obtain ⟨hk, h0, -, -, -, -, -, -, -, -, hj, -, -, -⟩ := id hctx
  have := hk
  have := h0
  have he : 0 < e := by
    obtain ⟨w, N, hw, hN, -, he, -⟩ := hj.2
    rw [he]
    exact Nat.mul_pos hw hN
  have hIdl := hj.1
  have hB0n : IsNormalDomE (awayE (sys.chart K a0) g0) := by
    have h1 := isNormalDomE_autImage K σ0.symm hB.1
    rwa [hBeq, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_symm_autImage] at h1
  have hB0K : ∀ a : K, (a : E) ∈ fracE (awayE (sys.chart K a0) g0) := by
    have h1 := field_mem_fracE_autImage K σ0.symm hB.2.1
    rwa [hBeq, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_symm_autImage] at h1
  have hEt0 : IsEtaleChart K (sys.charts K) (awayE (sys.chart K a0) g0) := by
    refine isEtaleChart_of_isEtaleOver K (sys.charts K) hB0n hB0K a0 1 ?_
    rw [autImage_one_subalgebra]
    exact isEtaleOver_awayE _ _ hg0 hg00
  have hSy0 : IsSystemChart K (sys.charts K) (awayE (sys.chart K a0) g0) :=
    isSystemChart_awayE_member K (sys.charts K) a0 hg0 hg00
  have hjB : j B = σ0 '' j (awayE (sys.chart K a0) g0) := by
    rw [hBeq]; exact hIdl.2.2 σ0 _ hEt0 hSy0
  obtain ⟨I0, hI0⟩ := (hIdl.1 _ hEt0 hSy0).1
  have hJB0 : j (awayE (sys.chart K a0) g0) ⊆ awayE (sys.chart K a0) g0 := by
    rw [hI0]; rintro _ ⟨y, -, rfl⟩; exact y.2
  have hph0' : σ0.symm ph ∈ j (awayE (sys.chart K a0) g0) := by
    rw [hjB] at hph
    obtain ⟨y, hy, hyx⟩ := hph
    rw [← hyx, σ0.symm_apply_apply]
    exact hy
  have hs0 : (σ0.symm s) ^ e = σ0.symm ph := by rw [← map_pow, hs]
  have hph00 : σ0.symm ph ≠ 0 := (map_ne_zero σ0.symm).2 hph0
  have hC : rootChart B (j B) ph s =
      autImage K σ0 (rootChart (awayE (sys.chart K a0) g0) (j (awayE (sys.chart K a0) g0)) (σ0.symm ph) (σ0.symm s)) := by
    rw [autImage_rootChart K σ0 _ _ (σ0.symm ph) (σ0.symm s) e he hs0 hJB0 (hJB0 hph0'), ← hjB, ← hBeq,
      σ0.apply_symm_apply, σ0.apply_symm_apply]
  have key := exists_isWit_autImage K (sys'.charts K) σ0 _
    (rootChartEtaleLocalClause_basicOpen Good K F X π V Y CS P Yi sys v j e N' c hctx sys' hb a0 hg0 hg00 hEt0 hph0' hph00 hs0)
  rw [hC]
  intro Q hQ
  obtain ⟨c', τ, B'', Q'', w⟩ := key Q hQ
  exact ⟨c', τ, B'', Q'', w⟩

theorem rootChartsAreEtaleCharts (Good : CoverGoodness k E) : RootChartsAreEtaleCharts Good := rootChartsAreEtaleCharts_of_local Good (rootChartEtaleLocalClause Good)

end Foliation.AllRanks.Global.Stages

end
