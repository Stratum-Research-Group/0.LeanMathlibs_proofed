import Foliation.AllRanks.Global.Assembly.ZariskiChartLayerAssembly
import Foliation.AllRanks.Global.Assembly.TraceOfLocalizationCarrier

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

namespace Foliation.AllRanks.Global.Assembly

theorem hasZariskiOrbifoldChartModelWithEtaleOverlaps_of_hasCompatibleTopKummerCharts (hOV : OverlapCommonEtaleChart.{u}) (hT5 : KummerAutomorphismFixingPointIsTrivial.{u}) (H1 : IntegralClosureFractionField.{u}) (H2 : IntegralClosureGaloisStable.{u}) (H3 : IntegralClosureSmoothOffDivisor.{u})
    (H4 : DominatesVanishingLocusIffEquationMemPrime.{u}) (hPR : ExistsGoodPrincipalizationRule.{u}) (h3a : PrincipalizedResolutionProperties.{u}) (hFT : FreeStronglyGoodTangentModule.{u})
    (h6p : KummerDescendedPieceProperties.{u}) (h6c : KummerQuotientModelComplete.{u}) (h6s : KummerQuotientModelSeparated.{u}) (h6d : KummerQuotientModelDominates.{u})
    (h6i : KummerQuotientModelIsoOffZ.{u}) (h7 : KummerPieceIsFaithfulAbelianQuotient.{u}) (hGE : StronglyGoodOffBoundaryOnKummerChart.{u})
    (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (hF : ∀ D ∈ F, ∀ D' ∈ F, ⁅D, D'⁆ ∈ F)
    (sX : ℕ) (AX : Fin sX → Subalgebra k K) (hXc : IsCompleteModel k AX) (hXs : IsSmoothModel k AX)
    (hXsm : ∀ j, Algebra.Smooth k (AX j)) (π : IdealSheaf k K) (hπ : IsCoherentIdeal (spaceOfAffineCharts AX) π)
    (hGG : ∀ R ∈ spaceOfAffineCharts AX, (1 : K) ∈ π R → IsFreeStronglyGoodAtSubring F R) (hTLc : HasCompatibleTopKummerCharts K F AX π) :
    HasZariskiOrbifoldChartModelWithEtaleOverlaps k K F AX π := by
  have hT : CompleteSmoothModelHypotheses K F AX π := ⟨hF, hXc, hXs, hXsm, hπ, hGG⟩
  obtain ⟨R, hR⟩ := Curves.GaloisCharts.exists_isFunctorialEquivariantResolutionRule EquivariantResolution.equivariantResolutionExists
  obtain ⟨P, hP⟩ := hPR
  obtain ⟨s1, A1, hc1, -, hd1, hi1, -, nc, A, f, L, hTC, hKC, hcov⟩ := hTLc
  have hf0 : ∀ c, f c ≠ 0 := fun c => (hTC c).2.2.2.1
  have hKL : ∀ c, K ≤ L c := fun c => (hTC c).2.2.2.2.2.1
  have hKum : ∀ c, IsKummerRadicalExtension K (L c) := fun c => (hTC c).2.2.2.2.2.2.1
  have hab : ∀ c, IsAbelianOverSubfield K (L c) := fun c => (hTC c).2.2.2.2.2.2.2.1
  have hfD : ∀ c, ((f c : K) : E) ∈ integralClosureInField K (A c) (L c) := fun c => (hTC c).2.2.2.2.2.2.2.2.1
  have hic : ∀ c, IsIntegrallyClosed (integralClosureInField K (A c) (L c)) := fun c => (hTC c).2.2.2.2.2.2.2.2.2.1
  have hfg : ∀ c, (integralClosureInField K (A c) (L c)).FG := fun c => (hTC c).2.2.2.2.2.2.2.2.2.2.1
  have hgood : ∀ c, InvariantIdeals.IsFoliationGood K F (integralClosureInField K (A c) (L c)) {((f c : K) : E)} := fun c =>
    (hTC c).2.2.2.2.2.2.2.2.2.2.2.2
  have hDL : ∀ c, integralClosureInField K (A c) (L c) ≤ (L c).toSubalgebra := fun c => inf_le_right
  have hDfrac : ∀ c, ∀ z ∈ L c, ∃ a ∈ integralClosureInField K (A c) (L c), ∃ b ∈ integralClosureInField K (A c) (L c), b ≠ 0 ∧ z = a / b :=
    fun c => H1 k E K hK F sX s1 AX π A1 (A c) (f c) (L c) (hTC c)
  have hDst : ∀ c, IsAutomorphismStable K (integralClosureInField K (A c) (L c)) := fun c =>
    H2 k E K hK F sX s1 AX π A1 (A c) (f c) (L c) (hTC c)
  let fD : ∀ c, integralClosureInField K (A c) (L c) := fun c => ⟨_, hfD c⟩
  have hfD0 : ∀ c, fD c ≠ 0 := fun c h => hf0 c (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have hσ : ∀ c, ∀ σ : E ≃ₐ[K] E, ∃ u ∈ integralClosureInField K (A c) (L c), σ (fD c : E) = u * fD c := fun c σ =>
    ⟨1, (integralClosureInField K (A c) (L c)).one_mem, by rw [one_mul]; exact σ.commutes (f c)⟩
  have hs3 := fun c => h3a R hR P hP k E K hK (integralClosureInField K (A c) (L c)) (hfg c) (hic c) (hDst c) (fD c) (hfD0 c) (hσ c)
  choose n Eq r x hEq using fun c => (hs3 c).2.2.2.2.2.2.2.2
  have hDE : ∀ c q, integralClosureInField K (A c) (L c) ≤ Eq c q := fun c q => ((hEq c).1 q).1
  have hEfg : ∀ c q, (Eq c q).FG := fun c q => ((hEq c).1 q).2.1
  have hEsm : ∀ c q, Algebra.Smooth k (Eq c q) := fun c q => ((hEq c).1 q).2.2.1
  have hEst : ∀ c q, IsAutomorphismStable K (Eq c q) := fun c q => ((hEq c).1 q).2.2.2.1
  have hmem : ∀ c, ∀ O : Subalgebra k E, O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K (A c) (L c)) (hfg c) (fD c) ↔
      ∃ q, Curves.GaloisCharts.IsLocalRingOfPiece k (Eq c q) O := fun c => (hEq c).2.1
  have hT1 := fun c q => ((hEq c).2.2 q).1
  have hT2 := fun c q => ((hEq c).2.2 q).2.1
  have hT3 := fun c q => ((hEq c).2.2 q).2.2

  have hEL : ∀ c q, Eq c q ≤ (L c).toSubalgebra := by
    intro c q z hz
    let O := Curves.GaloisCharts.localizationSubalgebra' (Eq c q) ⊥ Ideal.isPrime_bot
    have hO : Curves.GaloisCharts.IsLocalRingOfPiece k (Eq c q) O := ⟨⊥, Ideal.isPrime_bot, Curves.GaloisCharts.coe_localizationSubalgebra' _ _ _⟩
    have hzO : z ∈ O := by
      show z ∈ (O : Set E)
      rw [Curves.GaloisCharts.coe_localizationSubalgebra']
      exact Foliation.Curves.GaloisCharts.subalgebra_coe_mem_localizationSet Ideal.isPrime_bot ⟨z, hz⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := (hs3 c).2.1 O ((hmem c O).2 ⟨q, hO⟩) z hzO
    exact (L c).div_mem (hDL c ha) (hDL c hb)
  have hEfrac : ∀ c q, ∀ z ∈ L c, ∃ a ∈ Eq c q, ∃ b ∈ Eq c q, b ≠ 0 ∧ z = a / b := by
    intro c q z hz
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hDfrac c z hz
    exact ⟨a, hDE c q ha, b, hDE c q hb, hb0, rfl⟩
  have hS6 := fun c q => h6p k E K (L c) hK (hKL c) (hKum c) (Eq c q) (hEfg c q) (hEL c q) (hEfrac c q) (hEst c q)

  let J : Type := Σ c : Fin nc, Fin (n c)
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Eqq : J → Subalgebra k E := fun j => Eq j.1 j.2
  let A2 : Fin (Fintype.card J) → Subalgebra k K := fun i => interSubfield K (Eqq (eJ.symm i))

  have locW : ∀ Rr : Subalgebra k K, IsLocalRingOfModel k A2 Rr ↔
      ∃ c, ∃ O ∈ principalizedResolutionLocalRings R P k (integralClosureInField K (A c) (L c)) (hfg c) (fD c), Rr = interSubfield K O := by
    intro Rr
    constructor
    · rintro ⟨i, Pr, hPr, hRr⟩
      obtain ⟨O, hO, rfl⟩ := ((hS6 (eJ.symm i).1 (eJ.symm i).2).2.2 Rr).1 ⟨Pr, hPr, hRr⟩
      exact ⟨(eJ.symm i).1, O, (hmem _ O).2 ⟨_, hO⟩, rfl⟩
    · rintro ⟨c, O, hO, rfl⟩
      obtain ⟨q, hq⟩ := (hmem c O).1 hO
      obtain ⟨Pr, hPr, hPe⟩ := ((hS6 c q).2.2 (interSubfield K O)).2 ⟨O, hq, rfl⟩
      refine ⟨eJ ⟨c, q⟩, ?_⟩
      have h3 : A2 (eJ ⟨c, q⟩) = interSubfield K (Eqq ⟨c, q⟩) :=
        congrArg (fun y => interSubfield K (Eqq y)) (eJ.symm_apply_apply _)
      rw [h3]
      exact ⟨Pr, hPr, hPe⟩

  have hvc : IsValuativelyComplete k A2 := by
    intro V hV
    obtain ⟨Rw, hRw, hdw⟩ := hc1.2.2 V hV
    obtain ⟨c, p, hp, hpe⟩ := hcov Rw hRw
    have hAV : (A c : Set K) ⊆ V := fun a ha => hdw.1 (by
      show a ∈ Rw
      rw [hpe]
      exact Algebra.subset_adjoin (Or.inl ha))
    obtain ⟨O, hO, hdO⟩ := h6c R hR P hP k E K F sX s1 AX π A1 (A c) (f c) (L c) (hTC c) (hfg c) (hfD c) V hV hAV
    exact ⟨interSubfield K O, (locW _).2 ⟨c, O, hO, rfl⟩, hdO⟩
  have hmd : Foliation.Statement.CompleteModels.IsModelData k A2 := by
    refine ⟨?_, fun i => ⟨(hS6 (eJ.symm i).1 (eJ.symm i).2).1, (hS6 (eJ.symm i).1 (eJ.symm i).2).2.1⟩⟩
    obtain ⟨_, ⟨i, _⟩, _⟩ := hvc ⊤ (fun c => ValuationSubring.mem_top _)
    exact Fin.pos i
  have hsep : IsSeparatedModel k A2 := by
    intro V hV R₁ R₂ hR₁ hR₂ hd₁ hd₂
    obtain ⟨c₁, O₁, hO₁, rfl⟩ := (locW R₁).1 hR₁
    obtain ⟨c₂, O₂, hO₂, rfl⟩ := (locW R₂).1 hR₂
    exact h6s R hR P hP k E K hK F sX s1 AX π A1 hT hc1 hd1 (A c₁) (f c₁) (L c₁) (hTC c₁) (A c₂) (f c₂) (L c₂)
      (hTC c₂) (hKC c₁ c₂) (hfg c₁) (hfD c₁) (hfg c₂) (hfD c₂) O₁ hO₁ O₂ hO₂ V hV hd₁ hd₂
  have hdom : ModelDominates k A2 AX := by
    intro Rr hRr
    obtain ⟨c, O, hO, rfl⟩ := (locW Rr).1 hRr
    obtain ⟨R1, hR1, hd⟩ := h6d R hR P hP k E K F sX s1 AX π A1 (A c) (f c) (L c) (hTC c) (hfg c) (hfD c) O hO
    obtain ⟨R', hR', hd'⟩ := hd1 R1 hR1
    exact ⟨R', hR', Foliation.AllRanks.Global.Assembly.ringDominates_trans_set hd' hd⟩
  have hiso : IsIsoOffVanishingLocus π A2 AX := by
    constructor
    · intro O hO h1
      obtain ⟨c, hOc⟩ := hcov O (hi1.1 O hO h1)
      obtain ⟨O', hO', hO'e⟩ := (h6i R hR P hP k E K hK F sX s1 AX π A1 hT hi1 (A c) (f c) (L c) (hTC c) (hfg c)
        (hfD c)).1 O hO h1 hOc
      exact (locW O).2 ⟨c, O', hO', hO'e.symm⟩
    · intro O' O hO' hO h1 hd
      obtain ⟨c, Ob, hOb, rfl⟩ := (locW O').1 hO'
      exact (h6i R hR P hP k E K hK F sX s1 AX π A1 hT hi1 (A c) (f c) (L c) (hTC c) (hfg c) (hfD c)).2 Ob hOb O
        hO h1 hd

  have hch := fun j : J => h7 k E K (L j.1) hK (hKL j.1) (hKum j.1) (hab j.1) F (Eqq j) (hEfg j.1 j.2)
    (hEL j.1 j.2) (hEfrac j.1 j.2) (hEst j.1 j.2)
  choose Γ iG iF iA iS ψ hψb hψc hψs hψf hκ using hch

  have hOVJ : ∀ (j j' : J) (p : Ideal (Eqq j)) (p' : Ideal (Eqq j')), p.IsPrime → p'.IsPrime →
      localizationSet k (interSubfield K (Eqq j)) ((p.comap (FixedPoints.subring (Eqq j) (Γ j)).subtype).comap (ψ j)) =
        localizationSet k (interSubfield K (Eqq j')) ((p'.comap (FixedPoints.subring (Eqq j') (Γ j')).subtype).comap (ψ j')) →
      ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (a : Eqq j →ₐ[k] C) (a' : Eqq j' →ₐ[k] C) (m : Ideal C),
        Algebra.FiniteType k C ∧ a.toRingHom.Etale ∧ a'.toRingHom.Etale ∧
        m.IsPrime ∧ m.comap a = p ∧ m.comap a' = p' ∧
        ∃ (Om : Type u) (_ : Field Om) (ρ : K →+* Om) (γ : C →+* Om), Function.Injective γ ∧
          (∀ z : interSubfield K (Eqq j), γ (a ((ψ j z : FixedPoints.subring (Eqq j) (Γ j)) : Eqq j)) = ρ (z : K)) ∧
          (∀ z : interSubfield K (Eqq j'), γ (a' ((ψ j' z : FixedPoints.subring (Eqq j') (Γ j')) : Eqq j')) = ρ (z : K)) := by
    intro j j' p p' hp hp' hloc
    have hid : ∀ (j : J) (q' : Ideal (Eqq j)), (q'.comap (FixedPoints.subring (Eqq j) (Γ j)).subtype).comap (ψ j) =
        q'.comap (intersectionInclusion K (Eqq j)) := by
      intro j q'
      ext a
      simp only [Ideal.mem_comap]
      have : ((ψ j a : FixedPoints.subring (Eqq j) (Γ j)) : Eqq j) = intersectionInclusion K (Eqq j) a :=
        Subtype.ext (hψc j a)
      rw [← this]
      rfl
    rw [hid j p, hid j' p'] at hloc
    obtain ⟨C, τ, a, a', hCfg, ha, ha', hae, hae', m, hm, hmp, hmp'⟩ := hOV R hR P hP k E K hK F sX s1 AX π A1 hT hc1 hd1
      (A j.1) (f j.1) (L j.1) (hTC j.1) (A j'.1) (f j'.1) (L j'.1) (hTC j'.1) (hKC j.1 j'.1) (hfg j.1) (hfD j.1)
      (hfg j'.1) (hfD j'.1)
      (Eqq j) (hDE j.1 j.2) (hEL j.1 j.2) (hEfrac j.1 j.2) (hEfg j.1 j.2) (hEsm j.1 j.2) (hEst j.1 j.2)
      (fun O hO => (hmem j.1 O).2 ⟨j.2, hO⟩)
      (Eqq j') (hDE j'.1 j'.2) (hEL j'.1 j'.2) (hEfrac j'.1 j'.2) (hEfg j'.1 j'.2) (hEsm j'.1 j'.2) (hEst j'.1 j'.2)
      (fun O hO => (hmem j'.1 O).2 ⟨j'.2, hO⟩)
      p p' hp hp' (Curves.GaloisCharts.localizationSubalgebra' (Eqq j) p hp) (Curves.GaloisCharts.localizationSubalgebra' (Eqq j') p' hp') rfl rfl
      (SetLike.coe_injective (by
        rw [coe_interSubfield_localization K (L j.1) hK (hKum j.1) (Eqq j) (hEL j.1 j.2) (hEst j.1 j.2) p hp,
          coe_interSubfield_localization K (L j'.1) hK (hKum j'.1) (Eqq j') (hEL j'.1 j'.2) (hEst j'.1 j'.2) p' hp']
        exact hloc))
    refine ⟨C, inferInstance, inferInstance, a, a', m, (Subalgebra.fg_iff_finiteType _).1 hCfg, hae, hae', hm, hmp, hmp',
      E, inferInstance, algebraMap K E, C.subtype, Subtype.val_injective, fun z => ?_, fun z => ?_⟩
    · show ((a ((ψ j z : FixedPoints.subring (Eqq j) (Γ j)) : Eqq j) : C) : E) = ((z : K) : E)
      rw [ha]
      exact hψc j z
    · show ((a' ((ψ j' z : FixedPoints.subring (Eqq j') (Γ j')) : Eqq j') : C) : E) = ((z : K) : E)
      rw [ha', hψc j' z]
      exact τ.commutes (z : K)
  refine ⟨Fintype.card J, A2, ⟨hmd, hsep, hvc⟩, hdom, hiso, ULift.{u} (Fin (Fintype.card J)), inferInstance,
    fun i => i.down, fun i => ↥(Eqq (eJ.symm i.down)), fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun i => Γ (eJ.symm i.down), fun i => iG _, fun i => iF _, fun i => iA _,
    fun i => iS _, fun i => ψ (eJ.symm i.down), fun i => RingHom.Etale.of_bijective (hψb _), fun i => hψb _, fun i c => ?_, ?_,
    ?_, fun i => ?_⟩
  · exact Subtype.ext ((hψc _ _).trans rfl)
  · rintro Rr ⟨i, Pr, hPr, hRr⟩
    let e := RingEquiv.ofBijective (ψ (eJ.symm i)) (hψb (eJ.symm i))
    haveI := hPr
    refine ⟨ULift.up i, Pr.comap e.symm.toRingHom, Ideal.comap_isPrime _ _, ?_⟩
    have hQ : (Pr.comap e.symm.toRingHom).comap (ψ (eJ.symm i)) = Pr := by
      ext a
      show e.symm (e a) ∈ Pr ↔ a ∈ Pr
      rw [e.symm_apply_apply]
    rw [hRr]
    exact congrArg (localizationSet k (A2 i)) hQ.symm
  ·
    exact fun i i' p p' hp hp' hloc => hOVJ (eJ.symm i.down) (eJ.symm i'.down) p p' hp hp' hloc
  · set j := eJ.symm i.down with hj
    refine ⟨hEsm j.1 j.2, (Subalgebra.fg_iff_finiteType _).1 (hEfg j.1 j.2), ?_⟩
    obtain ⟨κ, hκa, hκt⟩ := hκ j
    refine ⟨κ, r j.1 j.2, x j.1 j.2, hκa, fun q' hq' => ?_, fun p hp => hT2 j.1 j.2 p hp, ?_, ?_, ?_, hψf j, ?_⟩
    · have hid : (q'.comap (FixedPoints.subring (Eqq j) (Γ j)).subtype).comap (ψ j) =
          q'.comap (intersectionInclusion K (Eqq j)) := by
        ext a
        simp only [Ideal.mem_comap]
        have : ((ψ j a : FixedPoints.subring (Eqq j) (Γ j)) : Eqq j) = intersectionInclusion K (Eqq j) a :=
          Subtype.ext (hψc j a)
        rw [← this]
        rfl
      rw [hid]
      exact (H4 k E K hK F sX s1 AX π A1 hT hc1 hd1 (A j.1) (f j.1) (L j.1) (hTC j.1) (Eqq j) (hDE j.1 j.2)
        (hEL j.1 j.2) (hEst j.1 j.2) (hEfrac j.1 j.2) q' hq').trans (hT1 j.1 j.2 q' hq')
    · intro g l p hp _ _
      obtain ⟨σ, hσg⟩ := hψs j g
      obtain ⟨w, -, hwx⟩ := hT3 j.1 j.2 σ l
      refine ⟨1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1), ?_⟩
      have hgx : g • x j.1 j.2 l = w * x j.1 j.2 l := Subtype.ext ((hσg _).trans hwx)
      rw [hgx, one_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    ·
      intro g l
      obtain ⟨σ, hσg⟩ := hψs j g
      obtain ⟨w, hw, hwx⟩ := hT3 j.1 j.2 σ l
      have hgx : g • x j.1 j.2 l = w * x j.1 j.2 l := Subtype.ext ((hσg _).trans hwx)
      rw [hgx]
      exact Ideal.span_singleton_mul_left_unit hw _
    ·
      intro g p hp hx hgp b
      obtain ⟨σ, hσg⟩ := hψs j g
      have hfp : ¬ ∃ a ∈ p, (a : E) = ((f j.1 : K) : E) := fun h => by
        obtain ⟨l, hl⟩ := (hT1 j.1 j.2 p hp.isPrime).1 h
        exact hx l hl
      refine Subtype.ext ((hσg b).trans (hT5 k E K F sX s1 AX π A1 (A j.1) (f j.1) (L j.1) (hTC j.1) (hDfrac j.1)
        (Eqq j) (hDE j.1 j.2) (hEL j.1 j.2) (hEfg j.1 j.2) (hEst j.1 j.2) p hp hfp σ (fun b' hb' => ?_) b b.2))
      have e : g • b' = ⟨σ b', hEst j.1 j.2 σ b' b'.2⟩ := Subtype.ext (hσg b')
      rw [← e]
      exact hgp b' hb'
    · obtain ⟨hb, hsg⟩ := hFT R hR P hP k E K hK F hF (L j.1) (hKL j.1) (integralClosureInField K (A j.1) (L j.1)) (hfg j.1)
        (hic j.1) (hDL j.1) (hDfrac j.1) (hDst j.1) (fD j.1) (hfD0 j.1) (hσ j.1)
        (H3 k E K hK F sX s1 AX π A1 hT hd1 hi1 (A j.1) (f j.1) (L j.1) (hTC j.1) (hfD j.1)) (hgood j.1)
        (fun p _ hp => hGE k E K hK F sX s1 AX π A1 hT hd1 hi1 (A j.1) (f j.1) (L j.1) (hTC j.1) (hfD j.1) p hp)
        (Eqq j) (r j.1 j.2) (x j.1 j.2) (hDE j.1 j.2) (hEfg j.1 j.2) (hEsm j.1 j.2)
        (fun O hO => (hmem j.1 O).2 ⟨j.2, hO⟩) (hT1 j.1 j.2) (hT2 j.1 j.2)
      rw [hκt (r j.1 j.2) (x j.1 j.2)]
      exact ⟨hb, fun p _ => hsg p⟩

theorem zariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps_of_existsCompatibleTopKummerChartsOfRadical (hOV : OverlapCommonEtaleChart.{u}) (hT5 : KummerAutomorphismFixingPointIsTrivial.{u}) (H1 : IntegralClosureFractionField.{u}) (H2 : IntegralClosureGaloisStable.{u}) (H3 : IntegralClosureSmoothOffDivisor.{u})
    (H4 : DominatesVanishingLocusIffEquationMemPrime.{u}) (hPR : ExistsGoodPrincipalizationRule.{u}) (hTLR : ExistsCompatibleTopKummerChartsOfRadical.{u}) (h3a : PrincipalizedResolutionProperties.{u})
    (hFT : FreeStronglyGoodTangentModule.{u}) (h6p : KummerDescendedPieceProperties.{u}) (h6c : KummerQuotientModelComplete.{u}) (h6s : KummerQuotientModelSeparated.{u})
    (h6d : KummerQuotientModelDominates.{u}) (h6i : KummerQuotientModelIsoOffZ.{u}) (h7 : KummerPieceIsFaithfulAbelianQuotient.{u}) (hGE : StronglyGoodOffBoundaryOnKummerChart.{u}) :
    ZariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps.{u} := by
  intro k E _ _ _ _ _ _ K hK F hF sX AX hXc hXs hXsm π hπ hrad hGG
  exact hasZariskiOrbifoldChartModelWithEtaleOverlaps_of_hasCompatibleTopKummerCharts hOV hT5 H1 H2 H3 H4 hPR h3a hFT h6p h6c h6s h6d h6i h7 hGE k E K hK F hF sX AX
    hXc hXs hXsm π hπ hGG (hTLR k E K hK F sX AX π ⟨hF, hXc, hXs, hXsm, hπ, hGG⟩ hrad)

end Foliation.AllRanks.Global.Assembly
