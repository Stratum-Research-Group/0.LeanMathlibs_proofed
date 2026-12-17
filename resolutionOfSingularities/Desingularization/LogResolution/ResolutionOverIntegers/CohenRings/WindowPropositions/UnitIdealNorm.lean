import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.NormalizedBlowupIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u
section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
theorem isUnitIn_comap_iff (ib : Kb →ₐ[kb] K) (R : Subalgebra kb K) (x : Kb) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (R.comap ib) x ↔ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (ib x) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff ib ib.toRingHom.injective]

def restrictPoint (ib : Kb →ₐ[kb] K) (ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb where
  R := ζ.R.comap ib
  v := fun f => ζ.v (ib f)
  junk := fun x hx => ζ.junk _ hx
  nonneg := fun x => ζ.nonneg _
  one := by simp only [map_one]; exact ζ.one
  mul := fun x hx y hy => by simp only [map_mul]; exact ζ.mul _ hx _ hy
  add := fun x hx y hy => by simp only [map_add]; exact ζ.add _ hx _ hy
  triv := fun c => by simp only [AlgHom.commutes]; exact ζ.triv c
  supp := fun x hx => by
    exact (ζ.supp _ hx).trans (not_congr (isUnitIn_comap_iff ib ζ.R x).symm)
end
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {kb : Type u} [Field kb]
theorem toFun_restrict {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K)
    {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {τ : TiltPoint Vp kb Kb} (hzw : LiesOverSeminormPoint z ζ) (hτ : TiltPointRestriction.IsRestriction ib z τ)
    (f : Kb) : ζ.v (ib f) = τ.seminorm f := by
  obtain ⟨-, hzv⟩ := hzw
  obtain ⟨hτR, hτη⟩ := hτ
  rw [hzv]
  unfold TiltPoint.seminorm
  by_cases hgm : f ∈ τ.R
  · have hg' : ib f ∈ z.R := by rw [hτR] at hgm; exact hgm
    rw [dif_pos hg', dif_pos hgm, hτη f hgm hg']
  · have hg' : ib f ∉ z.R := fun h => hgm (by rw [hτR]; exact h)
    rw [dif_neg hg', dif_neg hgm]

theorem over_restrictPoint {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K)
    {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {τ : TiltPoint Vp kb Kb} (hzw : LiesOverSeminormPoint z ζ) (hτ : TiltPointRestriction.IsRestriction ib z τ) :
    τ.LiesOver (restrictPoint ib ζ) := by
  refine ⟨?_, fun f => toFun_restrict ib hzw hτ f⟩
  show ζ.R.comap ib = τ.R
  rw [hτ.1, hzw.1]

end
theorem tiltNorm_eq_normAtPoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]
    {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb} (h : τ.LiesOver w) (W : PointSpace kb Kb) (J : IdealSheaf kb Kb) :
    TiltSncPrincipalIffOfMoveRefinement.idealNorm W J τ = idealNorm W J w := by
  have hc : ∀ R, TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ R ↔ w.IsCentredAt R := fun R => by
    unfold TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter LocalSeminorm.IsCentredAt; rw [h.1]; simp only [h.2]
  unfold TiltSncPrincipalIffOfMoveRefinement.idealNorm idealNorm
  congr 1
  ext t
  simp only [hc, h.2]

theorem tiltCenter_iff {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb} (h : τ.LiesOver w)
    (W : PointSpace kb Kb) (R : Subalgebra kb Kb) : IsCenterOfTiltPointIn W τ R ↔ R ∈ W ∧ TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ R := by
  have hc : ∀ (w' : LocalSeminorm kb Kb), τ.LiesOver w' → (TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ R ↔ w'.IsCentredAt R) := fun w' h' => by
    unfold TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter LocalSeminorm.IsCentredAt; rw [h'.1]; simp only [h'.2]
  constructor
  · rintro ⟨hR, w', h', hc'⟩
    exact ⟨hR, (hc w' h').2 hc'⟩
  · rintro ⟨hR, ht⟩
    exact ⟨hR, w, h, (hc w h).1 ht⟩

section
variable {kb : Type u} [Field kb]
theorem spanIn_subset {K : Type u} [Field K] [Algebra kb K] (R : Subalgebra kb K) (S : Set K) (hS : S ⊆ R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Algebra.smul_def]; exact R.mul_mem r.2 hx

theorem idealNorm_eq_one_of_one_mem_pullback (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (hJ : A.F.IsAdmissibleIdeal A.space J) (w : A.Point) (R : Subalgebra kb A.K)
    (hR : R ∈ A.space) (hc : w.HasCenterOn R) (h1 : (1 : A.K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R) : A.idealNorm J w = 1 := by
  obtain ⟨hidl, -, hcos⟩ := hJ
  have hsub : ∀ R₂ ∈ A.space, J R₂ ⊆ R₂ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₂ (J R₂) = J R₂ := by
    intro R₂ hR₂
    obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := A.F.var
    have : R₂ ∈ ⋃ B ∈ s, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec B := hX ▸ hR₂
    simp only [Set.mem_iUnion] at this
    obtain ⟨B, hB, hR₂B⟩ := this
    have hspec : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec B ⊆ A.space := by
      intro R₃ h3; show R₃ ∈ A.F.X; rw [hX]; exact Set.mem_biUnion hB h3
    obtain ⟨S, -, hSB, -, hJS⟩ := hidl B (hch B hB) hspec
    rw [hJS R₂ hR₂B]
    refine ⟨spanIn_subset R₂ S ?_, ?_⟩
    · obtain ⟨q, -, rfl⟩ := hR₂B
      intro x hx
      exact Algebra.subset_adjoin (Or.inl (hSB hx))
    · unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn; rw [Submodule.span_eq]
  have h1J : (1 : A.K) ∈ J R := by
    obtain ⟨-, n, hn⟩ := hcos R hR h1
    rw [one_pow, (hsub R hR).2] at hn
    exact hn
  have hG : IsGreatest {t | ∃ R ∈ A.F.X, w.HasCenterOn R ∧ ∃ f ∈ J R, t = w.v f} 1 := by
    refine ⟨⟨R, hR, hc, 1, h1J, w.one.symm⟩, ?_⟩
    rintro t ⟨R₂, hR₂, hc₂, f, hf, rfl⟩
    exact (hc₂.2 f ((hsub R₂ hR₂).1 hf)).1
  exact hG.csSup_eq
end
def DominatedIffOfNormPowEq (kb : Type u) [Field kb] : Prop := ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (s J₁ J₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (c d : ℕ),
  A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space J₁ → A.F.IsAdmissibleIdeal A.space J₂ → 1 ≤ c → 1 ≤ d →
  (∀ w ∈ A.F.tube A.space, A.idealNorm J₁ w ^ c = A.idealNorm J₂ w ^ d) → ∀ w ∈ A.F.tube A.space, (A.IsDominatedAt s J₁ w ↔ A.IsDominatedAt s J₂ w)

theorem isDominatedAt_iff_of_normalizedBlowup_eq {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) {I₁ I₂ J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K}
    (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.space I₁ = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.space I₂) (w : A.Point) : A.IsDominatedAt I₁ J w ↔ A.IsDominatedAt I₂ J w := by
  show Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.ModelControlsIdealAt A.F I₁ J w ↔ Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.ModelControlsIdealAt A.F I₂ J w
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.ModelControlsIdealAt
  have h' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.F.X I₁ = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalizedBlowup A.F.X I₂ := h
  rw [h']

theorem idealNorm_one {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) {w : A.Point} (hw : ∃ R ∈ A.space, w.HasCenterOn R) :
    A.idealNorm A.oneIdeal w = 1 := by
  obtain ⟨R, hR, hc⟩ := hw
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm A.F.X A.oneIdeal w = 1
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨R, hR, hc, 1, R.one_mem, w.one.symm⟩, ?_⟩
  rintro t ⟨R', -, hc', f, hf, rfl⟩
  exact (hc'.2 f hf).1

theorem eq_of_reflTransGen {PY : Type u} (R : PY → PY → Prop) (g : PY → ℝ) (hg : ∀ z z', R z z' → g z' = g z)
    {z z' : PY} (h : Relation.ReflTransGen R z z') : g z' = g z := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [hg _ _ hbc, ih]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
theorem invariantIdeal_one {j : ℕ} (G : TorusGrading k K j) (V : PointSpace k K) : G.IsHomogeneousIdeal V (unitIdeal : IdealSheaf k K) := by
  intro A _ _ _
  refine ⟨{1}, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact A.one_mem
  · intro f hf
    rw [Set.mem_singleton_iff.mp hf]
    exact ⟨0, G.one⟩
  · intro R _
    exact (ToricResolution.SimplicialReduction.spanIn_singleton_one R).symm

theorem cosupportedIn_one_pullback {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) :
    IsCosupportedIn V (unitIdeal : IdealSheaf k K) (pullback F.X F.π) := by
  intro R _ f hf
  refine ⟨ToricResolution.SimplicialReduction.pullback_apply_subset F.var F.idl R hf, 0, ?_⟩
  rw [pow_zero]
  exact Submodule.subset_span R.one_mem

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ}
  {t : Fin m → k}
omit [FaithfulSMul k K] in
theorem unitNorm_eq_normAtPoint {P : UntiltPoint Vp k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) (W : PointSpace k K) (J : IdealSheaf k K) :
    untiltIdealNorm W J P = idealNorm W J w := by
  have hc : ∀ R, IsCenter P R ↔ w.IsCentredAt R := fun R => by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter LocalSeminorm.IsCentredAt; rw [h.1]; simp only [h.2]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm idealNorm
  congr 1
  ext t
  simp only [hc, h.2]
omit [FaithfulSMul k K] in
theorem unitNorm_one {W : PointSpace k K} {P : UntiltPoint Vp k K t} (h : ∃ R ∈ W, IsCenter P R) : untiltIdealNorm W (unitIdeal : IdealSheaf k K) P = 1 := by
  obtain ⟨R, hR, hc⟩ := h
  have h1 := hc.2 1 R.one_mem
  have hv : P.seminorm 1 = 1 := le_antisymm h1.1 (not_lt.mp fun hlt =>
    (h1.2.mp hlt) ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩)
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨R, hR, hc, 1, R.one_mem, hv.symm⟩, ?_⟩
  rintro r' ⟨R', -, hc', f, hf, rfl⟩
  exact (hc'.2 f hf).1
theorem isStable_one {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K t) (V : PointSpace k K) (T : IdealSheaf k K) :
    IsMonomialRadiusStable F om V T V (unitIdeal : IdealSheaf k K) := by
  refine ⟨ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal V, invariantIdeal_one F.G V, cosupportedIn_one_pullback F V, ?_⟩
  intro P hP Q hQ
  rw [unitNorm_one hQ.2.1.2.2.1, unitNorm_one hP.1.2.2.1]
end
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om omD : UntiltPointRel Vp Λ KV t}
theorem exists_chain_of_lies (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) {ζ : yy.A.Point} {P : UntiltPoint Vp Λ KV t} (h : SeminormPointLiesOver yy ζ P) :
    ∃ (z : TubeTiltPoint Vp yy.A) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
      ζ ∈ yy.A.F.tube yy.A.space ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧ LiesOverSeminormPoint z.1 ζ ∧ UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P ∧
      TiltPointRestriction.IsRestriction yy.ib z.1 τ ∧ yy.tiltData.T.Corresponds P' τ ∧ τ.LiesOver wb := by
  obtain ⟨hζ, hP, z, hz, hl⟩ := h
  obtain ⟨P', τ, h1, h2, h3⟩ := (yy.lies_eq z ⟨P, hP⟩).1 hl
  exact ⟨z, P', τ, _, hζ, hP, hz, h1, h2, h3, over_restrictPoint yy.ib hz h2⟩

theorem isConstOnUnitBall_iff_isDominatedAt_oneIdeal_of_forall (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD) (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD)
    (hSt : yy.A.IsStable yy.A.oneIdeal) (hN : normalizedBlowup V (unitIdeal : IdealSheaf Λ KV) = V)
    (hB : ∀ (I J : IdealSheaf Λ KV) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
      yy.A.IsStable I' → yy.A.IsStable J' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' →
      ∀ ζ P, SeminormPointLiesOver yy ζ P → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
      (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ yy.A.IsDominatedAt I' J' ζ)) :
    ∀ (J : IdealSheaf Λ KV) (J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V J → yy.A.IsStable J' →
      IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' → ∀ ζ P, SeminormPointLiesOver yy ζ P → (IsConstOnUnitBall F V V J P ↔ yy.A.IsDominatedAt yy.A.oneIdeal J' ζ) := by
  intro J J' hJ hJ' hM ζ P hl
  have hM1 : IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V (unitIdeal : IdealSheaf Λ KV) yy.A.oneIdeal := by
    refine ⟨1, 1, le_rfl, le_rfl, fun ζ' P' hl' => ?_⟩
    obtain ⟨hP', -⟩ := hl'.2
    rw [pow_one, pow_one, idealNorm_one yy.A hl'.1.2.2, unitNorm_one hP'.1.2.2.1]
  have hsnc : ∀ R ∈ normalizedBlowup V (unitIdeal : IdealSheaf Λ KV), IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := by
    intro R hR _
    rw [hN] at hR
    exact hstd.2.2.2.2.2.2.2.1.2.1 R hR
  have h := hB unitIdeal J yy.A.oneIdeal J' (isStable_one F om V Tv) hJ hSt hJ' hM1 hM ζ P hl hsnc
  rwa [hN] at h

end
theorem normalizedBlowupOneOfVariety_of_base (p : ℕ) [Fact p.Prime] (Λ : Type u) [CommRing Λ] (hN : NormalizedBlowupProperties Λ) (hB : ChartAxioms Λ) (hNV : NormalizedBlowupIsVariety Λ)
    (hO : OpenSubsetIsVariety Λ) : TiltIdealCorrespondence.NormalizedBlowupUnitIdealEq p Λ := by
  intro KV _ _ _ j F eqv V Tv r₀ hw
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVW⟩, -⟩ := hw
  by_cases hne : V.Nonempty
  · have hW : IsNormalVariety (normalizedBlowup F.X J) := (hNV KV j F F.X J F.var F.inv hJ.1 hJ.2.1).1
    exact ToricResolution.SimplicialReduction.normalizedBlowup_unitIdeal hN hB (hO KV V _ hW hVW hne)
  · ext R'
    constructor
    · intro h
      obtain ⟨R, hR, -⟩ := h
      exact absurd ⟨R, hR⟩ hne
    · intro h
      exact absurd ⟨R', h⟩ hne

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination
