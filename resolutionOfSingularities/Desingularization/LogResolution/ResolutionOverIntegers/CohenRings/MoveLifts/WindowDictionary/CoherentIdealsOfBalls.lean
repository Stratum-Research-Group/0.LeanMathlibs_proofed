import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isOpenSubspace_self {X : PointSpace k K} (h : IsNormalVariety X) : IsOpenSubspace X X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := h
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  refine ⟨B, hch B hB, hRB, ?_⟩
  rw [hX]
  exact Set.subset_biUnion_of_mem hB

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem apply_subset_of_isCoherentIdeal {X : PointSpace k K} {J : IdealSheaf k K} (hX : IsNormalVariety X) (hJ : IsCoherentIdeal X J) {R : Subalgebra k K}
    (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) (by rw [hXs]; exact Set.subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  have hAR : A ≤ R := le_of_mem_spec hRA
  intro x hx
  exact Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => hAR (hSA hy)) R.zero_mem
    (fun x y _ _ hx hy => R.add_mem hx hy) (fun a x _ hx => by
      rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx) hx

end

section
variable {V : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ}
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_coherentIdeal_idealNorm_eq_pow_of_ball {red₀ : Λ →+* kb} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} {hW : FrobeniusLiftBase Λ p kb red₀ s t φ}
    (hT : NormFunctionTransfer V Λ kb hW) (hAC : MonicPolynomialsHaveRoots V) (Ib : IdealSheaf kb Kb) (hIi : IsCoherentIdeal T.Fb.X Ib)
    (hIc : IsCosupportedIn T.Fb.X Ib (pullback T.Fb.X T.Fb.π))
    (hM : ∃ M : ℕ, ∀ (P : UntiltPoint V Λ K t) (r : ℝ) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) (wb : LocalSeminorm kb Kb),
      T.IsUniformizerNorm P r → T.Corresponds P τ → τ.LiesOver wb → r ^ M ≤ idealNorm T.Fb.X Ib wb)
    (hBall : ∀ (P Q : UntiltPoint V Λ K t) (r : ℝ) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) (w w' : LocalSeminorm kb Kb),
        T.IsUniformizerNorm P r → T.InClosedBall P Q r → T.Corresponds P τ → T.Corresponds Q τ' →
        τ.LiesOver w → τ'.LiesOver w' → idealNorm T.Fb.X Ib w = idealNorm T.Fb.X Ib w') :
    ∃ (d : ℕ) (J : IdealSheaf Λ K), 0 < d ∧ IsCoherentIdeal T.F.X J ∧ IsCosupportedIn T.F.X J (pullback T.F.X T.F.π) ∧
      ∀ (P : UntiltPoint V Λ K t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) (w : LocalSeminorm Λ K) (wb : LocalSeminorm kb Kb), T.Corresponds P τ → P.LiesOver w → τ.LiesOver wb →
        w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F T.F.X → idealNorm T.F.X J w = idealNorm T.Fb.X Ib wb ^ d := by
  classical
  obtain ⟨M, hM⟩ := hM
  have hIsub : ∀ R ∈ T.Fb.X, Ib R ⊆ R := fun R hR => apply_subset_of_isCoherentIdeal T.Fb.var hIi hR
  have hB' : ∀ (P Q : UntiltPoint V Λ K t) (r : ℝ) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb), T.IsUniformizerNorm P r → T.InClosedBall P Q r → T.Corresponds P τ →
      T.Corresponds Q τ' → tiltIdealNorm T.Fb.X Ib τ = tiltIdealNorm T.Fb.X Ib τ' := by
    intro P Q r τ τ' h1 h2 h3 h4
    obtain ⟨w, hw⟩ := exists_liesOver_of_corresponds T h3
    obtain ⟨w', hw'⟩ := exists_liesOver_of_corresponds T h4
    rw [← idealNorm_eq_tiltIdealNorm_of_liesOver hw, ← idealNorm_eq_tiltIdealNorm_of_liesOver hw']
    exact hBall P Q r τ τ' w w' h1 h2 h3 h4 hw hw'
  have hsame : ∀ (P : UntiltPoint V Λ K t) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb), T.Corresponds P τ → T.Corresponds P τ' →
      tiltIdealNorm T.Fb.X Ib τ = tiltIdealNorm T.Fb.X Ib τ' := by
    intro P τ τ' h h'
    obtain ⟨D, hD, j, hj⟩ := exists_mem_charts_isChartLift_of_corresponds T h
    obtain ⟨r, hr, hb⟩ := exists_piNorm_ball_self_of_isChartLift T hD hj
    exact hB' P P r τ τ' hr hb h h'
  let G : UntiltPoint V Λ K t → ℝ := fun P => if h : ∃ τ, T.Corresponds P τ then tiltIdealNorm T.Fb.X Ib h.choose else 1
  have hG : ∀ (P : UntiltPoint V Λ K t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb), T.Corresponds P τ → G P = tiltIdealNorm T.Fb.X Ib τ := by
    intro P τ h
    have hE : ∃ τ, T.Corresponds P τ := ⟨τ, h⟩
    show (if h : ∃ τ, T.Corresponds P τ then tiltIdealNorm T.Fb.X Ib h.choose else 1) = _
    rw [dif_pos hE]
    exact hsame P _ τ hE.choose_spec h
  have hpart : ∀ (P : UntiltPoint V Λ K t) (r : ℝ), T.IsUniformizerNorm P r → ∃ τ, T.Corresponds P τ := by
    rintro P r ⟨D, hD, j, hj, -⟩
    exact exists_corresponds_of_isChartLift T hAC hD hj
  have hOC : T.OpensCorrespond T.F.X T.Fb.X :=
    ⟨isOpenSubspace_self T.F.var, isOpenSubspace_self T.Fb.var, fun _ _ _ _ _ hR hRb => iff_of_true hR.1 hRb.1⟩
  have hRationalIdealNormOnTilt : T.IsRationalIdealNormOnTilt T.Fb.X (tiltIdealNorm T.Fb.X Ib) :=
    ⟨1, Ib, one_pos, hIi, hIc, fun τ w hw _ => by rw [pow_one, idealNorm_eq_tiltIdealNorm_of_liesOver hw]⟩
  have hQU := (hT hAC K Kb jj T T.F.X T.Fb.X G (tiltIdealNorm T.Fb.X Ib) M hOC
    (fun P τ h => (hG P τ h).symm)
    (fun P r hr => by
      obtain ⟨τ, hτ⟩ := hpart P r hr
      obtain ⟨wb, hwb⟩ := exists_liesOver_of_corresponds T hτ
      rw [hG P τ hτ]
      refine ⟨?_, tiltIdealNorm_le_one hIsub τ⟩
      rw [← idealNorm_eq_tiltIdealNorm_of_liesOver hwb]
      exact hM P r τ wb hr hτ hwb)
    (fun P Q r hr hb => by
      obtain ⟨τ, hτ⟩ := hpart P r hr
      obtain ⟨D, hD, j, j', hj, hj', -, -⟩ := id hb
      obtain ⟨τ', hτ'⟩ := exists_corresponds_of_isChartLift T hAC hD hj'
      rw [hG P τ hτ, hG Q τ' hτ']
      exact (hB' P Q r τ τ' hr hb hτ hτ').symm)).2 hRationalIdealNormOnTilt
  obtain ⟨d, J, hd, hJi, hJc, hJ⟩ := hQU
  refine ⟨d, J, hd, hJi, hJc, fun P τ w wb hc hw hwb hwt => ?_⟩
  rw [← hJ P w hw hwt, hG P τ hc, idealNorm_eq_tiltIdealNorm_of_liesOver hwb]

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
