import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_seminorm (P' : UntiltPoint V k K' t) (f : K) : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').seminorm f = P'.seminorm (algebraMap K K' f) := by
  unfold UntiltPoint.seminorm
  by_cases h : f ∈ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').R
  · have h' : algebraMap K K' f ∈ P'.R := mem_comapBase.1 h
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : algebraMap K K' f ∉ P'.R := fun h2 => h (mem_comapBase.2 h2)
    rw [dif_neg h, dif_neg h']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_over {P' : UntiltPoint V k K' t} {w' : LocalSeminorm k K'} {w : LocalSeminorm k K} (hP : P'.LiesOver w') (hw : w'.RestrictsTo w) :
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').LiesOver w := by
  refine ⟨?_, fun f => ?_⟩
  · rw [hw.1, hP.1]; rfl
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_seminorm, hw.2 f, hP.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.isChartLift_restrictUntiltPoint {F₀ : EquivariantBoundaryVariety k K 0} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) {P' : UntiltPoint V k K' t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K') P' j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') j τ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a ha => ?_, h2, fun a s hs0 => ?_⟩
  · obtain ⟨ha1, ha2⟩ := h1 a ha
    refine ⟨ha1, ?_⟩
    change (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').seminorm a ≤ 1
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_seminorm]
    exact ha2
  · obtain ⟨hs, e⟩ := h3 a s hs0
    exact ⟨hs, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.inBall_restrictUntiltPoint {F₀ : EquivariantBoundaryVariety k K 0} {P' Q' : UntiltPoint V k K' t} {r : NNReal} {s : Bool}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K') P' Q' r s) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q') r s := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := h
  exact ⟨c, j, j', τ, τ', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.isChartLift_restrictUntiltPoint c h1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.isChartLift_restrictUntiltPoint c h2, h3, h4⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.untiltIdealNorm_restrictUntiltPoint_eq [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0}
    {l : ℕ} {X' : FrameOverBase F₀ l K'} {XB : FrameOverBase F₀ 0 K} {P' : UntiltPoint V k K' t} (hP' : P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) XB.F XB.F.X) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm XB.F.X XB.F.π (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P' := by
  obtain ⟨w', hw'⟩ := H.toPt m t K' p O V hCy P'
  have hres := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrictsTo_restrict (K := K) w'
  have hPw := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_over hw' hres
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hPw, GaussPoint.untiltIdealNorm_eq_idealNorm hw', BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' (GaussPoint.mem_boundaryTube_of_mem_untiltTube hw' hP').1 hres,
    BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL XB (GaussPoint.mem_boundaryTube_of_mem_untiltTube hPw hP).1 (restrictsTo_self _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.openMove_restrictUntiltPoint [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0}
    {N l : ℕ} {X' : FrameOverBase F₀ l K'} {XB : FrameOverBase F₀ 0 K} {P' Q' : UntiltPoint V k K' t} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q' true)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) XB.F XB.F.X) (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) XB.F XB.F.X) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) XB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q') true := by
  refine ⟨hP, hQ, ?_, fun i => i.elim0⟩
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.inBall_restrictUntiltPoint (K := K) h.2.2.1
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.untiltIdealNorm_restrictUntiltPoint_eq H hIP hOL hCy h.1 hP]
  exact hb
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.gaussPointRestrictsToBase_of_gaussPointAssumptions (k : Type u) [CommRing k] [IsLocalRing k] (H : GaussPoint.GaussPointAssumptions k) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k)
    (hRestrictionMemTube : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.RestrictionOfOpenMoveMemTube k) (hML : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.OpenMoveLiftsAlongRestriction k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointRestrictsToBase k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBaseWellBehaved hAC hCy hUnc F₀ N l X' hB hBig XB w' w hBB hw' hres hw
  have hp : F₀.p = p := F₀.pe
  have C' : GaussPoint.StandingHypotheses red sB φB V N X' := ⟨hBaseWellBehaved, hAC, hCy, hUnc, hB, hBig⟩
  have CB : GaussPoint.StandingHypotheses red sB φB V N XB := ⟨hBaseWellBehaved, hAC, hCy, hUnc, hB, hBB⟩
  obtain ⟨P', hP'w⟩ := hBig w' hw'
  have hP'X := GaussPoint.mem_untiltTube_of_mem_boundaryTube hP'w hw'
  have hPw : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').LiesOver w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_over hP'w hres
  have hPX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) XB.F XB.F.X := GaussPoint.mem_untiltTube_of_mem_boundaryTube hPw hw
  obtain ⟨g', hg'R, hg', -, -⟩ := GaussPoint.exists_gauss_seminorm_of_mem_untiltTube H C' hP'X
  obtain ⟨gB, hgBR, hgB, -, -⟩ := GaussPoint.exists_gauss_seminorm_of_mem_untiltTube H CB hPX
  have e' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V t N X' w' = g' :=
    GaussPoint.gaussPoint_eq_of_isGaussPoint H hw' (GaussPoint.isGaussPoint_of_isMove_closed H C' hg'R (GaussPoint.seminorm_eq_supOpenMoves_on_space H C' hg') (GaussPoint.isMove_closed_of_isMove_open (C'.isMove_refl H P' hP'X)) hP'w)
  have eB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V t N XB w = gB :=
    GaussPoint.gaussPoint_eq_of_isGaussPoint H hw (GaussPoint.isGaussPoint_of_isMove_closed H CB hgBR (GaussPoint.seminorm_eq_supOpenMoves_on_space H CB hgB) (GaussPoint.isMove_closed_of_isMove_open (CB.isMove_refl H _ hPX)) hPw)
  rw [e', eB]
  obtain ⟨R', hR', hcR'⟩ := hw'.1.2.2
  obtain ⟨RB, hRB, hcRB⟩ := hw.1.2.2
  obtain ⟨R₂, hR₂, hd₂⟩ := (hOL K K' F₀.toEquivariantBoundaryVariety l X' R' hR').2
  obtain ⟨R₁, hR₁, hd₁⟩ := (hOL K K F₀.toEquivariantBoundaryVariety 0 XB RB hRB).2
  have hc₁ : w.IsCentredAt R₁ := by
    have h0 := isCenteredAt_restrict_comapBase (K := K) w RB hcRB
    rw [restrict_eq_of_restrictsTo w w (restrictsTo_self w)] at h0
    exact GaussPointExistence.isCenteredAt_of_dominates h0 hd₁
  have hc₂ : w.IsCentredAt R₂ := by
    have h0 := isCenteredAt_restrict_comapBase (K := K) w' R' hcR'
    rw [restrict_eq_of_restrictsTo w' w hres] at h0
    exact GaussPointExistence.isCenteredAt_of_dominates h0 hd₂
  have e12 : R₁ = R₂ := H.ptf.cen_uniq F₀.var hR₁ hR₂ hc₁ hc₂
  subst e12
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := F₀.var
  have hR₁' := hR₁
  rw [hXs] at hR₁'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR₁'
  have hAR : A ≤ R₁ := (H.base.spec_iff.1 hRA).2.1
  have hcP' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R' := (GaussPoint.isCenter_iff_isCenteredAt hP'w).2 hcR'
  have hcP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') RB := (GaussPoint.isCenter_iff_isCenteredAt hPw).2 hcRB
  have hsup : ∀ f ∈ A, gB.v f = g'.v (algebraMap K K' f) := by
    intro f hf
    have hfB : f ∈ RB := by
      have := hd₁.1 (hAR hf)
      rwa [comapBase_self] at this
    have hf' : algebraMap K K' f ∈ R' := mem_comapBase.1 (hd₂.1 (hAR hf))
    rw [GaussPoint.seminorm_eq_supOpenMoves_on_space H CB hgB _ (GaussPoint.isMove_closed_of_isMove_open (CB.isMove_refl H _ hPX)) RB hRB hcP f hfB,
      GaussPoint.seminorm_eq_supOpenMoves_on_space H C' hg' _ (GaussPoint.isMove_closed_of_isMove_open (C'.isMove_refl H P' hP'X)) R' hR' hcP' _ hf']
    apply le_antisymm
    · refine csSup_le ⟨_, _, CB.isMove_refl H _ hPX, rfl⟩ ?_
      rintro r' ⟨Q, hQ, rfl⟩
      obtain ⟨Q', hQ', hv⟩ := hML K K' p O V κ red _ mt sB t φB hBaseWellBehaved hAC hCy F₀ N l X' XB hB hBig hBB P' Q hP'X hQ
      rw [← hv f]
      exact le_csSup (GaussPoint.bddAbove_seminorm_openMoves H C' X'.F.var subset_rfl (C'.isEquivariant_space H) hP'X hR' hcP' hf') ⟨Q', hQ', rfl⟩
    · refine csSup_le ⟨_, _, C'.isMove_refl H P' hP'X, rfl⟩ ?_
      rintro r' ⟨Q', hQ', rfl⟩
      have hQ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.openMove_restrictUntiltPoint H hIP hOL hCy hQ' hPX
        (hRestrictionMemTube K K' p O V κ red _ mt sB t φB hBaseWellBehaved hAC hCy F₀ N l X' XB hB hBig hBB P' Q' hQ' hPX)
      rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint_seminorm]
      exact le_csSup (GaussPoint.bddAbove_seminorm_openMoves H CB XB.F.var subset_rfl (CB.isEquivariant_space H) hPX hRB hcP hfB) ⟨_, hQ, rfl⟩
  have hresR : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrict (K := K) g').R = ⊤ :=
    eq_top_iff.2 fun x _ => mem_comapBase.2 (hg'R ▸ Algebra.mem_top)
  have := eq_of_toFun_eq_on_chart hgBR hresR (hch A hA) hsup
  rw [this]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrictsTo_restrict g'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint
