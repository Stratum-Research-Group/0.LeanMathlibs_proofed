import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.UnitIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RealPowerOfSeminorm
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u
variable {kb : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]

theorem idealNorm_nonneg (A : LocalizedFrame kb) (J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K) (w : A.Point) : 0 ≤ A.idealNorm J w :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.RealPowerOfNorm.idealNorm_nonneg A.space J w

theorem isDominatedAt_iff_of_idealNorm_pow_eq (hS : SeeingProperties kb) (A : LocalizedFrame kb) {s J₁ J₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K} {c d : ℕ}
    (hs : A.F.IsAdmissibleIdeal A.space s) (hJ₁ : A.F.IsAdmissibleIdeal A.space J₁) (hJ₂ : A.F.IsAdmissibleIdeal A.space J₂) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : ∀ w ∈ A.F.tube A.space, A.idealNorm J₁ w ^ c = A.idealNorm J₂ w ^ d) {w : A.Point} (hw : w ∈ A.F.normalizedTube) :
    A.IsDominatedAt s J₁ w ↔ A.IsDominatedAt s J₂ w := by
  by_cases hg : IsLogRegularAtCenter A.F s w
  · obtain ⟨η, hηL, hη⟩ := hS.gauss A s hs w hw hg
    rw [hη J₁ hJ₁, hη J₂ hJ₂,
      ← pow_left_inj₀ (idealNorm_nonneg A J₁ η) (idealNorm_nonneg A J₁ w) (by omega : c ≠ 0),
      ← pow_left_inj₀ (idealNorm_nonneg A J₂ η) (idealNorm_nonneg A J₂ w) (by omega : d ≠ 0),
      h η hηL.1, h w hw.1]
  · have e : ∀ J, A.F.IsAdmissibleIdeal A.space J → ¬ A.IsDominatedAt s J w := fun J hJ hsee =>
      hg ((hS.ops A s J J hs hJ hJ w hw.1).2.2.2.2.1 hsee)
    exact iff_of_false (e J₁ hJ₁) (e J₂ hJ₂)

theorem isPoint_of_mem_normalizedBlowup (L : CommutativeAlgebraHypotheses kb) (A : LocalizedFrame kb) {s : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    {R : Subalgebra kb A.K} (hR : R ∈ normalizedBlowup A.space s) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R := by
  obtain ⟨⟨S, -, -, hch, e⟩, -⟩ :=
    (L.localResolutionHypotheses.nv A.K A.j A.F A.F.X s A.F.var A.F.inv hs.1 hs.2.1).1
  rw [e] at hR
  obtain ⟨B, hB, hRB⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨B, hch B hB, hRB⟩

theorem toFun_pow_of_hasCenter {K' : Type u} [Field K'] [Algebra kb K'] (w : SeminormPoint kb K') {R : Subalgebra kb K'}
    (hc : w.HasCenterOn R) {f : K'} (hf : f ∈ R) (n : ℕ) : w.v (f ^ n) = w.v f ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (hc.1 (pow_mem hf n)) _ (hc.1 hf), ih, pow_succ]

theorem one_le_idealNorm (H : LocalResolutionHypotheses kb) (A : LocalizedFrame kb) {J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K} (hJ : A.F.IsAdmissibleIdeal A.space J)
    (hπ : A.F.IsAdmissibleIdeal A.space A.F.π) {w : A.Point} (hw : w ∈ A.F.tube A.space) (h1 : ¬ A.idealNorm A.F.π w < 1) :
    1 ≤ A.idealNorm J w := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
  obtain ⟨⟨f, hf, e⟩, -, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hπ
  have hfR : f ∈ R₀ := ideal_subset A.F.inv A.F.idl C.mem hf
  have hv1 : w.v f = 1 := le_antisymm (C.cen.2 f hfR).1 (by
    have : ¬ idealNorm A.F.X A.F.π w < 1 := h1
    rw [← e] at this
    exact not_lt.1 this)
  have hpull : f ∈ pullback A.F.X A.F.π R₀ :=
    Submodule.subset_span ⟨R₀, C.mem, ⟨le_rfl, subset_rfl⟩, hf⟩
  obtain ⟨-, n, hn⟩ := hJ.2.2 R₀ C.mem hpull
  obtain ⟨-, -, hb⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  have := (mem_and_toFun_le_of_mem_span C.cen (ideal_subset A.F.inv hJ.1 C.mem) (idealNorm_nonneg A J w) hb (f ^ n) hn).2
  rwa [toFun_pow_of_hasCenter w C.cen hfR, hv1, one_pow] at this

theorem see_iff_good (L : CommutativeAlgebraHypotheses kb) (hS : SeeingProperties kb) (A : LocalizedFrame kb) {s J : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K}
    (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h1 : ¬ A.idealNorm A.F.π w < 1) :
    A.IsDominatedAt s J w ↔ IsLogRegularAtCenter A.F s w := by
  refine ⟨(hS.ops A s J J hs hJ hJ w hw).2.2.2.2.1, ?_⟩
  rintro ⟨R, ⟨hR, hc⟩, ⟨c⟩⟩
  obtain ⟨τ, h0, hT, hco⟩ :=
    (L.taylorPt A.K (pullback A.F.X A.F.π) R (isPoint_of_mem_normalizedBlowup L A hs hR) c).1 1
  have H := L.localResolutionHypotheses
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
  have hle : R₀ ≤ R := C.le_of_isCenterInBlowup ⟨hR, hc⟩
  have hone : 1 ≤ A.idealNorm J w := one_le_idealNorm H A hJ (hS.st A).2.1.1 hw h1
  refine ⟨R, hR, hc, c, τ, h0, hT, fun f hf => ?_⟩
  rw [C.pullback_eq_span hc hle] at hf
  obtain ⟨-, p, m⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ
  have hfR : f ∈ R :=
    (mem_and_toFun_le_of_mem_span hc (fun x hx => hle (ideal_subset A.F.inv hJ.1 C.mem hx)) p.le m f hf).1
  refine le_trans ?_ hone
  show (⨆ d, w.v (MvPowerSeries.coeff d (τ f))) ≤ 1
  exact ciSup_le fun d => (hc.2 _ (hco (one_mem R) f hfR d)).1

theorem seeIdealPowAt_of_localizedFrameProperties (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (L : CommutativeAlgebraHypotheses kb) (hS : SeeingProperties kb) :
    DominatedIffOfNormPowEq kb := by
  intro A s J₁ J₂ c d hs hJ₁ hJ₂ hc hd h w hw
  by_cases h1 : A.idealNorm A.F.π w < 1
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
    have h0 : 0 < idealNorm A.F.X A.F.π w := (C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses (hS.st A).2.1.1).2.1
    have hL := RealPowerOfNorm.rpow_mem_normalizedTube A.F w hw h0 h1
    have e := isDominatedAt_iff_of_idealNorm_pow_eq hS A hs hJ₁ hJ₂ hc hd h hL
    exact (RealPowerOfNorm.modelControlsIdealAt_rpow_iff A.F s J₁ w _).symm.trans (e.trans (RealPowerOfNorm.modelControlsIdealAt_rpow_iff A.F s J₂ w _))
  · rw [see_iff_good L hS A hs hJ₁ hw h1, see_iff_good L hS A hs hJ₂ hw h1]

theorem seeIdealPowAt (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : DominatedIffOfNormPowEq kb :=
  seeIdealPowAt_of_localizedFrameProperties kb (localizedFrameProperties kb) (seeingCenterLogBlowupProperties kb).1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination
