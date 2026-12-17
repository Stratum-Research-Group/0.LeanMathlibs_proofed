import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointUniqueness
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase boundaryTube IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence (toFun_ne_zero_of_point_eq_top isCenteredAt_of_dominates exists_dominates_of_isBlowupModel isOpenSubspace_self)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k} {φ : k →+* k}
variable {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}

theorem gaussPoint_eq_of_forall_closedMove (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {P : UntiltPoint V k K' t} (hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    {w : LocalSeminorm k K'} (hPw : P.LiesOver w) {g : LocalSeminorm k K'} (hgR : g.R = ⊤)
    (hgX : ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenter Q R → ∀ f ∈ R, g.v f = supOpenMoves V N X' Q f) :
    gaussPoint V t N X' w = g :=
  gaussPoint_eq_of_isGaussPoint H (mem_boundaryTube_of_mem_untiltTube hPw hPX) (isGaussPoint_of_isMove_closed H C hgR hgX (isMove_closed_of_isMove_open (StandingHypotheses.isMove_refl H C P hPX)) hPw)

theorem gaussPoint_idealNorm_eq_and_mem_boundaryTube (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {P : UntiltPoint V k K' t} (hPX : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X)
    {w : LocalSeminorm k K'} (hPw : P.LiesOver w) {g : LocalSeminorm k K'} (hgR : g.R = ⊤)
    (hgX : ∀ Q, IsMove (some N) X' P Q false → ∀ R ∈ X'.F.X, IsCenter Q R → ∀ f ∈ R, g.v f = supOpenMoves V N X' Q f) :
    idealNorm X'.F.X X'.F.π g = idealNorm X'.F.X X'.F.π w ∧ g ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := by
  obtain ⟨-, -, ⟨R, hR, hc⟩, -⟩ := id hPX
  obtain ⟨⟨Rg, hRg, hcg⟩, hn⟩ := exists_isCentredAt_and_idealNorm_eq H C (H.sm K' l X'.F) (isOpenSubspace_self X'.F.var) (StandingHypotheses.isEquivariant_space H C) hPX hPX hR hc
    hgR (fun f hf => hgX P (isMove_closed_of_isMove_open (StandingHypotheses.isMove_refl H C P hPX)) R hR hc f hf) hPw (StandingHypotheses.isStableOn_boundaryIdeal H C)
  obtain ⟨A, hA, -, hAX⟩ := (isOpenSubspace_self X'.F.var).2 R hR
  have htop : (⊤ : Subalgebra k K') ∈ spec A := H.base.top hA.2.1
  refine ⟨hn, ⟨by rw [hgR]; exact hAX htop, ?_, Rg, hRg, hcg⟩, hn ▸ (mem_boundaryTube_of_mem_untiltTube hPw hPX).2⟩
  obtain ⟨S, -, -, ⟨f0, hf0, hf0'⟩, hS⟩ := X'.F.idl A hA hAX
  rw [hgR, hS ⊤ htop]
  have e : ((⟨f0⁻¹, trivial⟩ : ↥(⊤ : Subalgebra k K')) • f0) = 1 := by
    rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hf0'
  show (1 : K') ∈ (Submodule.span (↥(⊤ : Subalgebra k K')) S : Set K')
  rw [← e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hf0)

theorem gaussPoint_eq_of_closedMove (H : GaussPointAssumptions k) (C : StandingHypotheses red s φ V N X') {w w' : LocalSeminorm k K'} {P Q : UntiltPoint V k K' t} (hPw : P.LiesOver w)
    (hQw : Q.LiesOver w') (hM : IsMove (some N) X' P Q false) : gaussPoint V t N X' w' = gaussPoint V t N X' w := by
  obtain ⟨g, hgR, hg, -, -⟩ := exists_gauss_seminorm_of_mem_untiltTube H C hM.1
  have hgX := seminorm_eq_supOpenMoves_on_space H C hg
  rw [gaussPoint_eq_of_forall_closedMove H C hM.1 hPw hgR hgX]
  exact gaussPoint_eq_of_isGaussPoint H (mem_boundaryTube_of_mem_untiltTube hQw hM.2.1) (isGaussPoint_of_isMove_closed H C hgR hgX hM hQw)
end

variable (k : Type u) [CommRing k]

theorem gaussPoint_exists [IsLocalRing k] (H : GaussPointAssumptions k) : GaussPointExistsUnique k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy hUnc F₀ N l X' hB hBig w hw
  have C : StandingHypotheses red s φ V N X' := ⟨hW, hAC, hCy, hUnc, hB, hBig⟩
  obtain ⟨P, hPw⟩ := hBig w hw
  have hPX := mem_untiltTube_of_mem_boundaryTube hPw hw
  obtain ⟨g, hgR, hg, -, -⟩ := exists_gauss_seminorm_of_mem_untiltTube H C hPX
  have hgX := seminorm_eq_supOpenMoves_on_space H C hg
  have hgam := gaussPoint_eq_of_forall_closedMove H C hPX hPw hgR hgX
  have hz := gaussPoint_idealNorm_eq_and_mem_boundaryTube H C hPX hPw hgR hgX
  refine ⟨⟨g, isGaussPoint_of_isMove_closed H C hgR hgX (isMove_closed_of_isMove_open (StandingHypotheses.isMove_refl H C P hPX)) hPw⟩,
    fun g1 g2 h1 h2 => isGaussPoint_unique H hw h1 h2, fun hL => ?_, hgam ▸ hz.2⟩
  rw [hgam]
  exact ⟨hz.2.1, hz.1.trans hL.2⟩

theorem gam_mem_zTube [IsLocalRing k] (H : GaussPointAssumptions k) : GaussPointIsHomogeneousValuation k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy hUnc F₀ N l X' hB hBig w hw
  have C : StandingHypotheses red s φ V N X' := ⟨hW, hAC, hCy, hUnc, hB, hBig⟩
  obtain ⟨P, hPw⟩ := hBig w hw
  have hPX := mem_untiltTube_of_mem_boundaryTube hPw hw
  obtain ⟨g, hgR, hg, hhom, -⟩ := exists_gauss_seminorm_of_mem_untiltTube H C hPX
  rw [gaussPoint_eq_of_forall_closedMove H C hPX hPw hgR (seminorm_eq_supOpenMoves_on_space H C hg)]
  exact ⟨fun f hf => toFun_ne_zero_of_point_eq_top hgR hf, hhom⟩

theorem gaussPoint_idempotent_and_openMove_invariant [IsLocalRing k] (H : GaussPointAssumptions k) : GaussPointIdempotentAndOpenMoveInvariant k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy hUnc F₀ N l X' hB hBig w hw
  have C : StandingHypotheses red s φ V N X' := ⟨hW, hAC, hCy, hUnc, hB, hBig⟩
  obtain ⟨P, hPw⟩ := hBig w hw
  have hPX := mem_untiltTube_of_mem_boundaryTube hPw hw
  obtain ⟨g, hgR, hg, -, Qg, hQg, hQgo⟩ := exists_gauss_seminorm_of_mem_untiltTube H C hPX
  have hgX := seminorm_eq_supOpenMoves_on_space H C hg
  have hgam := gaussPoint_eq_of_forall_closedMove H C hPX hPw hgR hgX
  refine ⟨?_, fun w' ⟨P1, Q1, hP1, hQ1, hM⟩ => gaussPoint_eq_of_closedMove H C hP1 hQ1 (isMove_closed_of_isMove_open hM)⟩
  rw [hgam]
  exact gaussPoint_eq_of_isGaussPoint H (gaussPoint_idealNorm_eq_and_mem_boundaryTube H C hPX hPw hgR hgX).2 (isGaussPoint_of_isMove_closed H C hgR hgX hQg hQgo)

theorem gam_le_of_move [IsLocalRing k] (H : GaussPointAssumptions k) : GaussPointPreservesMonomialNorms k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy hUnc F₀ N l X' hB hBig W U hWm hUW hInv hE w hw R hR hc
  have C : StandingHypotheses red s φ V N X' := ⟨hW, hAC, hCy, hUnc, hB, hBig⟩
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_isBlowupModel hWm (hUW.1 hR)
  have hwX : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := ⟨⟨hw.1.1, hw.1.2.1, R₀, hR₀, isCenteredAt_of_dominates hc hd⟩, hw.2⟩
  obtain ⟨P, hPw⟩ := hBig w hwX
  have hPX := mem_untiltTube_of_mem_boundaryTube hPw hwX
  have hPU := mem_untiltTube_of_mem_boundaryTube hPw hw
  have hcP : IsCenter P R := (isCenter_iff_isCenteredAt hPw).2 hc
  have hWv := isNormalVariety_of_isBlowupModel H hWm
  obtain ⟨g, hgR, hg, -, -⟩ := exists_gauss_seminorm_of_mem_untiltTube H C hPX
  rw [gaussPoint_eq_of_forall_closedMove H C hPX hPw hgR (seminorm_eq_supOpenMoves_on_space H C hg)]
  have hgU : ∀ f ∈ R, g.v f = supOpenMoves V N X' P f :=
    fun f hf => hg W U hWm hUW hInv hE P (isMove_closed_of_isMove_open (StandingHypotheses.isMove_refl H C P hPX)) R hR hcP f hf
  refine ⟨fun f hf => ?_, fun m hm => ?_, fun J hJ => (exists_isCentredAt_and_idealNorm_eq H C hWm hUW hE hPX hPU hR hcP hgR hgU hPw hJ).2⟩
  · rw [hgU f hf]; exact supOpenMoves_le_one H C hWv hUW.1 hE hPX hPU hR hcP hf
  · rw [hgU m hm.1, hPw.2 m]
    apply le_antisymm
    · refine csSup_le ⟨P.seminorm m, P, StandingHypotheses.isMove_refl H C P hPX, rfl⟩ ?_
      rintro r ⟨Q, hQ, rfl⟩
      rw [(isCenter_and_seminorm_monomial_eq_of_isMove H hCy hWv hUW.1 hE hPU hR hcP hQ).2 m hm]
    · exact le_csSup (bddAbove_seminorm_openMoves H C hWv hUW.1 hE hPU hR hcP hm.1) ⟨P, StandingHypotheses.isMove_refl H C P hPX, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
