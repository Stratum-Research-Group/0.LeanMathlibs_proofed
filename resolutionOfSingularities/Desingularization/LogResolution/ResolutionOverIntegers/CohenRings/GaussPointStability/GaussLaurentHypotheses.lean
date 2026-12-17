import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentPolydiscGaussNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)
universe u

variable (k : Type u) [CommRing k]

structure GaussLaurentHypotheses [IsLocalRing k] : Prop where
  eval : ClosedMovesArePolydiscPoints k
  gl : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (n : ℕ),
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormLaurentIsLUB V n
  glo : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (n : ℕ),
    LaurentGaussNormEqSupOpenPolydisc V n
  gen : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (n : ℕ),
    ExistsGenericPolydiscPointLaurent V n

variable {k}

theorem infinite_of_frobeniusLiftBase [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}
    (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ) : Infinite k := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have hA : IsArtinianRing k := inferInstance
  have h0 : Ring.KrullDimLE 0 k := inferInstance
  have h1 := Ring.krullDimLE_iff.1 h0
  rw [hW.dim] at h1
  have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by exact_mod_cast h1
  norm_cast at h2

theorem cardinal_mk_le_max_of_isNormalVariety {K : Type u} [Field K] [Algebra k K] {X : PointSpace k K} (hX : IsNormalVariety X) :
    Cardinal.mk K ≤ max (Cardinal.mk k) Cardinal.aleph0 := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, -⟩, -⟩ := hX
  obtain ⟨⟨t, ht⟩, hfrac, -⟩ := hch A hA
  have hAc : Cardinal.mk A ≤ max (Cardinal.mk k) Cardinal.aleph0 := by
    have h1 := Algebra.cardinalMk_adjoin_le k (t : Set K)
    rw [ht] at h1
    refine h1.trans (max_le (max_le (le_max_left _ _) (Cardinal.mk_le_aleph0.trans (le_max_right _ _)))
      (le_max_right _ _))
  have hs : Function.Surjective (fun ab : A × A => (ab.1 : K) / ab.2) := fun x => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac x
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  calc Cardinal.mk K ≤ Cardinal.mk (A × A) := Cardinal.mk_le_of_surjective hs
    _ = Cardinal.mk A * Cardinal.mk A := by rw [Cardinal.mk_prod, Cardinal.lift_id]
    _ ≤ max (Cardinal.mk k) Cardinal.aleph0 * max (Cardinal.mk k) Cardinal.aleph0 := mul_le_mul' hAc hAc
    _ = max (Cardinal.mk k) Cardinal.aleph0 := Cardinal.mul_eq_self (le_max_right _ _)

theorem supClosedMovesLeSupOpenMoves [IsLocalRing k] (H : GaussLaurentHypotheses k) : SupClosedMovesLeSupOpenMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hac hCy F₀ N l X' hb hbig P hP f hf
  obtain ⟨n, π₀, ρ, h, F, hπ, hρ0, hρ1, hi, -, hiii, -⟩ :=
    H.eval K K' p O V κ red e mt s t φ hW hac hCy F₀ N l X' hb hbig P hP
  have hGL := H.gl p O V n π₀ ρ h l (F f) hπ hρ0 hρ1
  have hGLO := H.glo p O V n π₀ ρ h l (F f) hπ hρ0 hρ1
  have hnn : 0 ≤ supOpenMoves V N X' P f :=
    Real.sSup_nonneg fun t ⟨Q, _, ht⟩ => ht ▸ seminorm_nonneg Q f
  have hbdd : BddAbove {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = Q.seminorm f} :=
    ⟨1, by rintro r ⟨Q, hQ, rfl⟩; exact valuation_le_one_of_closedMove hf (isMove_closed_of_isMove_open hQ)⟩
  have hG : laurentGaussNorm V π₀ ρ h (F f) ≤ Real.toNNReal (supOpenMoves V N X' P f) := by
    refine hGLO.2 ?_
    rintro _ ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
    obtain ⟨Q, hQ, hv⟩ := hiii q hq1 hq2 hq3
    show laurentNormAt V π₀ h (F f) q ≤ _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn, ← hv f hf]
    exact le_csSup hbdd ⟨Q, hQ, rfl⟩
  have hG' : (laurentGaussNorm V π₀ ρ h (F f) : ℝ) ≤ supOpenMoves V N X' P f := by
    have := NNReal.coe_le_coe.2 hG
    rwa [Real.coe_toNNReal _ hnn] at this
  refine Real.sSup_le ?_ hnn
  rintro r ⟨Q, hQ, rfl⟩
  obtain ⟨q, hq1, hq2, hv⟩ := hi Q hQ
  rw [hv f hf]
  refine le_trans ?_ hG'
  exact NNReal.coe_le_coe.2 (hGL.1 ⟨q, ⟨hq1, hq2⟩, rfl⟩)

theorem existsGenericClosedMove [IsLocalRing k] (H : GaussLaurentHypotheses k) : ExistsGenericClosedMove k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hac hCy hUnc F₀ N l X' hb hbig P hP
  obtain ⟨n, π₀, ρ, h, F, hπ, hρ0, hρ1, hi, hii, -, hiv⟩ :=
    H.eval K K' p O V κ red e mt s t φ hW hac hCy F₀ N l X' hb hbig P hP
  have : Infinite k := infinite_of_frobeniusLiftBase hW
  have hcard : Cardinal.mk {f : K' // IsRegularOnClosedMoves V N X' P f} < Cardinal.mk (ResClasses V) :=
    lt_of_le_of_lt ((Cardinal.mk_subtype_le _).trans (cardinal_mk_le_max_of_isNormalVariety X'.F.var))
      (max_lt hUnc (lt_of_le_of_lt (Cardinal.aleph0_le_mk k) hUnc))
  obtain ⟨q, hq1, hq2, hqv⟩ := H.gen p O V n π₀ ρ h {f : K' // IsRegularOnClosedMoves V N X' P f} l (fun f => F f.1)
    hπ hρ0 hρ1 hcard
  obtain ⟨Q, hQ, hQR, hQv⟩ := hii q hq1 hq2 fun f hf hf0 => by
    rw [hqv ⟨f, hf⟩]; exact hiv f hf hf0
  refine ⟨Q, hQ, hQR, fun f hf => ?_⟩
  refine Real.sSup_le ?_ (seminorm_nonneg Q f)
  rintro r ⟨Q', hQ', rfl⟩
  obtain ⟨q', hq1', hq2', hv'⟩ := hi Q' hQ'
  rw [hv' f hf, hQv f hf, hqv ⟨f, hf⟩]
  exact NNReal.coe_le_coe.2 ((H.gl p O V n π₀ ρ h l (F f) hπ hρ0 hρ1).1 ⟨q', ⟨hq1', hq2'⟩, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
