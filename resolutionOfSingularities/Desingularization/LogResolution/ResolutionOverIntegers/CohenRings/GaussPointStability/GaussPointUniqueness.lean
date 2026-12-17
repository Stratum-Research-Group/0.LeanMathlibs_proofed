import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k} {φ : k →+* k}
variable {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.exists_isCentredAt_and_idealNorm_eq [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.GaussPointAssumptions k) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.StandingHypotheses red s φ V N X') {W U : PointSpace k K'} (hWm : X'.F.IsBlowupModel W) (hUW : IsOpenSubspace U W)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some N) X' U) {P : UntiltPoint V k K' t} (hPX : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F X'.F.X)
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := t) X'.F U) {R : Subalgebra k K'} (hR : R ∈ U) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {g : LocalSeminorm k K'}
    (hgR : g.R = ⊤) (hg : ∀ f ∈ R, g.v f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' P f) {w : LocalSeminorm k K'} (hPw : P.LiesOver w) {J : IdealSheaf k K'}
    (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some N) X' W U J) : (∃ Rg ∈ U, g.IsCentredAt Rg) ∧ idealNorm W J g = idealNorm W J w := by
  have hW := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isNormalVariety_of_isBlowupModel H hWm
  obtain ⟨A, hA, hRA, hAU⟩ := hUW.2 R hR
  have hAR : A ≤ R := (H.base.spec_iff.1 hRA).2.1
  obtain ⟨S, hSfin, hSA, ⟨f0, hf0, -⟩, hS⟩ := hJ.1 A hA (hAU.trans hUW.1)
  have hle : ∀ f ∈ A, g.v f ≤ 1 := fun f hf => by
    rw [hg f (hAR hf)]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves_le_one H C hW hUW.1 hE hPX hP hR hc (hAR hf)
  obtain ⟨Rg, hRgA, hcg⟩ := H.ptf.cen_ex (w := g) (A := A) (by rw [hgR]; exact le_top) hle
  have hARg : A ≤ Rg := (H.base.spec_iff.1 hRgA).2.1
  have hcw : w.IsCentredAt R := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hPw).1 hc
  have ng := H.ptf.norm hW (hUW.1 (hAU hRgA)) hcg hSfin ⟨f0, hf0⟩ (hSA.trans hARg) (hS Rg hRgA)
  have nw := H.ptf.norm hW (hUW.1 hR) hcw hSfin ⟨f0, hf0⟩ (hSA.trans hAR) (hS R hRA)
  obtain ⟨s1, hs1, e1⟩ := ng.1
  obtain ⟨s2, hs2, e2⟩ := nw.1
  refine ⟨⟨Rg, hAU hRgA, hcg⟩, le_antisymm ?_ ?_⟩
  · rw [e1, hg s1 (hAR (hSA hs1))]
    refine csSup_le ⟨P.seminorm s1, P, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.StandingHypotheses.isMove_refl H C P hPX, rfl⟩ ?_
    rintro r' ⟨Q, hQ, rfl⟩
    obtain ⟨wQ, hwQ⟩ := H.toPt m t K' p O V C.cy Q
    have hcQ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hwQ).1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_and_seminorm_monomial_eq_of_isMove H C.cy hW hUW.1 hE hP hR hc hQ).1
    have h1 := (H.ptf.norm hW (hUW.1 hR) hcQ hSfin ⟨f0, hf0⟩ (hSA.trans hAR) (hS R hRA)).2 s1
      (by rw [hS R hRA]; exact Submodule.subset_span hs1)
    calc Q.seminorm s1 = wQ.v s1 := (hwQ.2 s1).symm
      _ ≤ idealNorm W J wQ := h1
      _ = idealNorm W J w := by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hwQ, hJ.2.2.2 P hP Q hQ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hPw]
  · rw [e2]
    calc w.v s2 = P.seminorm s2 := hPw.2 s2
      _ ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' P s2 :=
          le_csSup (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.bddAbove_seminorm_openMoves H C hW hUW.1 hE hP hR hc (hAR (hSA hs2))) ⟨P, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.StandingHypotheses.isMove_refl H C P hPX, rfl⟩
      _ = g.v s2 := (hg s2 (hAR (hSA hs2))).symm
      _ ≤ idealNorm W J g := ng.2 s2 (by rw [hS Rg hRgA]; exact Submodule.subset_span hs2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isGaussPoint_of_isMove_closed [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.GaussPointAssumptions k) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.StandingHypotheses red s φ V N X') {P : UntiltPoint V k K' t} {g : LocalSeminorm k K'} (hgR : g.R = ⊤)
    (hgX : ∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R → ∀ f ∈ R, g.v f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' Q f)
    {Q : UntiltPoint V k K' t} (hQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false) {w' : LocalSeminorm k K'} (hQw : Q.LiesOver w') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsGaussPoint V t N X' w' g := by
  refine ⟨hgR, fun R hR hc f hf => ?_⟩
  have hw' : w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_boundaryTube_of_mem_untiltTube hQw hQ.2.1
  have hX := X'.F.var
  have e : {r | ∃ P' Q' : UntiltPoint V k K' t, P'.LiesOver w' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q' true ∧ r = Q'.seminorm f} =
      {r | ∃ P' ∈ {P' : UntiltPoint V k K' t | P'.LiesOver w'},
        r ∈ (fun P' => {r | ∃ Q', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q' true ∧ r = Q'.seminorm f}) P'} := by
    ext r; constructor
    · rintro ⟨P', Q', h1, h2, rfl⟩; exact ⟨P', h1, Q', h2, rfl⟩
    · rintro ⟨P', h1, Q', h2, rfl⟩; exact ⟨P', Q', h1, h2, rfl⟩
  rw [e]
  refine (sSup_biUnion_eq_of_forall_sSup_eq ⟨Q, hQw⟩ ?_ ?_ ?_).symm
  · intro P' hP'
    exact ⟨P'.seminorm f, P', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.StandingHypotheses.isMove_refl H C P' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_untiltTube_of_mem_boundaryTube hP' hw'), rfl⟩
  · intro P' hP'
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.bddAbove_seminorm_openMoves H C hX (fun _ h => h) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.StandingHypotheses.isEquivariant_space H C) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_untiltTube_of_mem_boundaryTube hP' hw') hR ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hP').2 hc) hf
  · intro P' hP'
    show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.supOpenMoves V N X' P' f = g.v f
    rw [H.indep K K' p O V κ red _ m s t φ C.wb C.ac C.cy F₀ N l X' C.b C.big P' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_untiltTube_of_mem_boundaryTube hP' hw') Q hQ.2.1
      (hP'.1.symm.trans hQw.1) (fun x => (hP'.2 x).symm.trans (hQw.2 x)) R hR ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hP').2 hc) f hf]
    exact (hgX Q hQ R hR ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hQw).2 hc) f hf).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isGaussPoint_unique [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.GaussPointAssumptions k) {w g g' : LocalSeminorm k K'} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X)
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsGaussPoint V t N X' w g) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsGaussPoint V t N X' w g') : g = g' := by
  obtain ⟨⟨-, -, R, hR, hc⟩, -⟩ := hw
  obtain ⟨A, hA, hRA, -⟩ := (isOpenSubspace_self X'.F.var).2 R hR
  exact eq_of_toFun_eq_on_mem_spec H.base h.1 h'.1 hA hRA fun f hf => (h.2 R hR hc f hf).trans (h'.2 R hR hc f hf).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.gaussPoint_eq_of_isGaussPoint [IsLocalRing k] (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.GaussPointAssumptions k) {w g : LocalSeminorm k K'} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsGaussPoint V t N X' w g) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint V t N X' w = g := by
  have hex : ∃ g, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsGaussPoint V t N X' w g := ⟨g, h⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.gaussPoint
  rw [dif_pos hex]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isGaussPoint_unique H hw hex.choose_spec h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
