import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherentLiftIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RadiusElementsBoundingPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_radicalIn_subset (R : Subalgebra k K) (I : Set K) : spanIn R (radicalIn R I) ⊆ radicalIn R I := by
  let N : Submodule R K := Submodule.span R I
  let I' : Ideal R := N.comap (Algebra.linearMap R K)
  have key : ∀ x : R, (x : K) ∈ radicalIn R I ↔ x ∈ I'.radical := by
    intro x
    constructor
    · rintro ⟨-, n, hn⟩
      exact ⟨n, by change ((x ^ n : R) : K) ∈ N; push_cast; exact hn⟩
    · rintro ⟨n, hn⟩
      refine ⟨x.2, n, ?_⟩
      have : ((x ^ n : R) : K) ∈ N := hn
      push_cast at this
      exact this
  intro y hy
  change y ∈ Submodule.span R (radicalIn R I) at hy
  let M' : Submodule R K := Submodule.map (Algebra.linearMap R K) (I'.radical : Submodule R R)
  have hsub : radicalIn R I ⊆ (M' : Set K) := by
    intro z hz
    exact ⟨⟨z, hz.1⟩, (key ⟨z, hz.1⟩).1 hz, rfl⟩
  have hy' : y ∈ M' := (Submodule.span_le.2 hsub) hy
  obtain ⟨x, hx, rfl⟩ := hy'
  exact (key x).2 hx

theorem dominates_comap (ι : K →ₐ[k] K') {R₀ : Subalgebra k K} {R : Subalgebra k K'} (hsub : ∀ x ∈ R₀, ι x ∈ R)
    (hnon : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) : Dominates (R.comap ι) R₀ := by
  refine ⟨fun x hx => hsub x hx, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hnon x hx
  refine ⟨h1, fun hU => h2 ⟨h1, fun h0 => hU.2.1 ?_, ?_⟩⟩
  · exact (map_eq_zero_iff ι ι.toRingHom.injective).1 h0
  · have := hU.2.2
    change ι x⁻¹ ∈ R at this
    rwa [map_inv₀] at this

theorem subset_pullback_of_dominates {W : PointSpace k K} {J : IdealSheaf k K} {S R : Subalgebra k K} (hR : R ∈ W) (hd : Dominates S R) :
    J R ⊆ pullback W J S :=
  fun f hf => Submodule.subset_span ⟨R, hR, hd, hf⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem untiltIdealNorm_eq_idealNorm_of_liesOver {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {w : LocalSeminorm Λ K} (h : P.LiesOver w) (W : PointSpace Λ K) (J : IdealSheaf Λ K) :
    untiltIdealNorm W J P = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w := by
  have hc : ∀ R, IsCenter P R ↔ w.IsCentredAt R := fun R => by
    unfold IsCenter LocalSeminorm.IsCentredAt; rw [h.1]; simp only [h.2]
  unfold untiltIdealNorm Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm
  congr 1
  ext r
  simp only [hc, h.2]

theorem idealNorm_tiltPoint_eq_of_liesOver {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]
    {τ : TiltPoint Vp kb Kb} {w : LocalSeminorm kb Kb} (h : τ.LiesOver w) (W : PointSpace kb Kb) (J : IdealSheaf kb Kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm W J τ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w := by
  have hc : ∀ R, IsTiltCenter τ R ↔ w.IsCentredAt R := fun R => by
    unfold IsTiltCenter LocalSeminorm.IsCentredAt; rw [h.1]; simp only [h.2]
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm
  congr 1
  ext r
  simp only [hc, h.2]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem isCosupportedIn_liftIdeal (hIΛ : IdealSheafProperties Λ) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (J : IdealSheaf Λ KV) (hJC : IsCosupportedIn V J (pullback F.X F.π)) :
    IsCosupportedIn yy.tiltData.T.F.X (liftIdeal yy J) (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) := by
  classical
  obtain ⟨-, -, -, hdom, -, -, -, -, hπc, -⟩ := yy.tiltData.clauses
  have hVvar : IsNormalVariety V := yy.FV_X ▸ yy.FV.var
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := by
    have := yy.FV.idl; rw [yy.FV_X, yy.FV_π] at this; exact this
  intro R hR
  obtain ⟨R₀, hR₀, hsub, hnon⟩ := hdom R hR
  rw [hπc R hR R₀ hR₀ hsub hnon]
  rw [yy.FV_X] at hR₀
  rw [yy.FV_X, yy.FV_π, hIΛ.pull_self hVvar hπV hR₀]
  have hd := dominates_comap yy.tiltData.ι hsub hnon
  refine subset_trans ?_ (spanIn_radicalIn_subset R _)
  change Submodule.span R _ ≤ Submodule.span R _
  apply Submodule.span_mono
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hyR, n, hn⟩ := hJC R₀ hR₀ hy
  refine ⟨hsub y hyR, n, ?_⟩
  rw [← map_pow]
  have h1 := image_spanIn_subset_spanIn_image yy.tiltData.ι hsub (J R₀) ⟨_, hn, rfl⟩
  have h2 : spanIn R (yy.tiltData.ι '' J R₀) ⊆ spanIn R (liftIdeal yy J R) := by
    change Submodule.span R _ ≤ Submodule.span R _
    apply Submodule.span_mono
    intro z hz
    apply Submodule.subset_span
    exact Set.image_mono (subset_pullback_of_dominates hR₀ hd) hz
  exact h2 h1

def toTiltPairWithCoherence (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : CoherentTiltPair Vp Λ yy.tiltData.Kh kb yy.tiltData.Kb t (j + yy.tiltData.r) :=
  { yy.tiltData.T with
    cohere := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    basis2 := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

end

end LiftedIdealNormBounds

namespace TiltIdealCorrespondence
theorem existsMatchedTiltIdealOfStable_of_chartAxioms (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hExistsDescendedIdealNormPow : LiftedIdealNormBounds.ExistsDescendedIdealNormPow p Λ kb)
    (hH2 : LiftedIdealNormBounds.ExistsRadiusElementBoundingPowers p Λ kb) (hPoly : LiftedIdealNormBounds.PolynomialBoundAtEveryBase p Λ kb) : ExistsMatchedTiltIdealOfStable p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I hTS
  have hTS' := hTS
  obtain ⟨hI, hIinv, hIC, hIst⟩ := hTS'
  have hball : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P Q (untiltIdealNorm V Tv P).toNNReal true →
      untiltIdealNorm V I Q = untiltIdealNorm V I P := fun P hP Q hQ hb => hIst P hP Q ⟨Or.inr hb, hQ⟩
  obtain ⟨d, Jb, hd, hJbI, hJbInv, hJbC, hm⟩ :=
    hExistsDescendedIdealNormPow O Vp red t KV F eqv V Tv r₀ om om hstd yy I ⟨hI, hIinv, hIC, hball⟩
  have hIX : IsCoherentIdeal yy.tiltData.T.F.X (liftIdeal yy I) := LiftedIdealNormBounds.isCoherentIdeal_liftIdeal hB hVar hIΛ yy I hI
  have hCX := LiftedIdealNormBounds.isCosupportedIn_liftIdeal hIΛ yy I hIC
  obtain ⟨Th, hch, hH⟩ := hH2 O Vp red t KV F eqv V Tv r₀ om om hstd yy
  obtain ⟨e, s, φ, hBd⟩ := hstd.1
  have hAC : MonicPolynomialsHaveRoots Vp := hstd.2.2.2.2.2.2.1
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap kb yy.tiltData.Kb).injective
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hAA, -, hXA, hAAb, -, hXAb, -⟩ := yy.tiltData.clauses
  have hXo : IsOpenSubspace yy.tiltData.T.F.X yy.tiltData.T.F.X := by
    rw [hXA]; exact ⟨subset_rfl, fun R hR => ⟨_, hAA, hR, subset_rfl⟩⟩
  have hXbo : IsOpenSubspace yy.tiltData.T.Fb.X yy.tiltData.T.Fb.X := by
    rw [hXAb]; exact ⟨subset_rfl, fun R hR => ⟨_, hAAb, hR, subset_rfl⟩⟩
  have hOC : yy.tiltData.T.OpensCorrespond yy.tiltData.T.F.X yy.tiltData.T.Fb.X :=
    ⟨hXo, hXbo, fun _ _ _ _ _ hR hRb => ⟨fun _ => hRb.1, fun _ => hR.1⟩⟩
  have hM : yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) d) Jb := by
    refine ⟨hOC, (hIΛ.ops hIX hIX).2.2.1 d, (hIΛ.ops_cos hXo hIX hIX hCX).2.2.2.1 d, hJbI, hJbC, ?_⟩
    intro P τ w wb h hO hOb htube
    obtain ⟨-, -, R, ⟨hR, -⟩, hc⟩ := htube
    rw [(hPΛ.norm_ops yy.tiltData.T.F.var hIX hIX ⟨R, hR, hc⟩).2.2.1 d, ← LiftedIdealNormBounds.untiltIdealNorm_eq_idealNorm_of_liesOver hO, hm P τ h,
      LiftedIdealNormBounds.idealNorm_tiltPoint_eq_of_liesOver hOb]
  exact ⟨d, Jb, hd, hM, hPoly O Vp red s t φ hBd hAC KV yy.tiltData.Kh yy.tiltData.Kb j yy.tiltData.r yy.FV (LiftedIdealNormBounds.toTiltPairWithCoherence yy) yy.tiltData.ι
    yy.tiltData.coord Th r₀ yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) d) Jb hch hM (hH I hTS d hd), hJbInv⟩
end TiltIdealCorrespondence

namespace LiftedIdealNormBounds
theorem inBall_closed_of_open {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ}
    {t : Fin m → k} {π : IdealSheaf k K} {U : PointSpace k K} {ι : K →ₐ[k] K'} {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K' t} {r : NNReal}
    (h : InBall (p := p) (π := π) (U := U) ι P Q r true) : InBall (p := p) (π := π) (U := U) ι P Q r false := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := h
  refine ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩
  simp only [ite_true, Bool.false_eq_true, ite_false] at h4 ⊢
  exact le_of_lt h4
end LiftedIdealNormBounds

namespace TiltSupremumLiftsOfMoveRefinement
theorem existsTiltIdealNormEqPow_of_extendedIdealNorm
    (hExistsDescendedIdealNormPow : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
      LiftedIdealNormBounds.ExistsDescendedIdealNormPow p Λ kb)
    (hD : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
      LiftedIdealNormBounds.ExtendedIdealNormEqRestriction p Λ kb) : ExistsTiltIdealNormEqPowOfBallConstant.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J hI hJinv hC hcl
  have hball : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P Q (untiltIdealNorm V Tv P).toNNReal true →
      untiltIdealNorm V J Q = untiltIdealNorm V J P := fun P hP Q hQ hb => hcl P hP Q hQ (LiftedIdealNormBounds.inBall_closed_of_open hb)
  obtain ⟨d, Jb, hd, h1, h2, h3, hm⟩ :=
    hExistsDescendedIdealNormPow p Λ kb O Vp red t KV F eqv V Tv r₀ om omD hstd yy J ⟨hI, hJinv, hC, hball⟩
  have hres := hD p Λ kb O Vp red t KV F eqv V Tv r₀ om omD hstd yy J ⟨hI, hJinv, hC, hball⟩
  refine ⟨Jb, d, hd, h1, h2, h3, ?_⟩
  intro P P' τ hP hR hCorr
  rw [← hm P' τ hCorr, hres P' P τ hP hR hCorr]
end TiltSupremumLiftsOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
