import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableModelGluing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.RationalIdealNorm Set
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {tp : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem pointwiseEqv_comm {i : ℕ} (s t : CubeStableModel V tp B T i) (w : CubeNormSphere T i) : ModelsSeeEachOther s t w ↔ ModelsSeeEachOther t s w := And.comm

theorem pointwiseEqv_trans (h : BaseGermAxioms V tp B T) {i : ℕ} (r s t : CubeStableModel V tp B T i) (w : CubeNormSphere T i) :
    ModelsSeeEachOther r s w → ModelsSeeEachOther s t w → ModelsSeeEachOther r t w := fun h1 h2 =>
  ⟨h.ps_trans i s r t.1 t.2 w h1.1 h2.1, h.ps_trans i s t r.1 r.2 w h2.2 h1.2⟩

theorem mem_germ_eqv_iff_mem_interior (h : BaseGermAxioms V tp B T) {i : ℕ} (s t : CubeStableModel V tp B T i) (w : CubeNormSphere T i) :
    w ∈ Desingularization.Patching.UniformizationData.equivLocus (G := cubeTowerGerm h) (i := i) s t ↔ w ∈ interior {w | ModelsSeeEachOther s t w} := by
  show w ∈ interior (seenMonomiallyLocus s ⟨t.1, 1, t.2, le_rfl⟩) ∩ interior (seenMonomiallyLocus t ⟨s.1, 1, s.2, le_rfl⟩) ↔ _
  rw [← interior_inter]; rfl

theorem germ_glue_of_pointwiseGlue (h : BaseGermAxioms V tp B T) (H : ModelsGlueAcrossLogRatio V tp B T) : (cubeTowerGerm h).CanGlue := by
  intro i K φ b c s t _ hbc hs ht he
  set a : StableRationalIdeal V tp B T i := φ.num
  set d : StableRationalIdeal V tp B T i := φ.den
  set ψ : CubeNormSphere T i → ℝ := fun w => logNorm a w - logNorm d w with hψ
  have hc : Continuous ψ := (h.lg_cont i a).sub (h.lg_cont i d)
  have hsa : ∀ w ∈ K, ψ w ≤ c → w ∈ interior (seenMonomiallyLocus s a) ∩ interior (seenMonomiallyLocus s d) := fun w hw hl => hs ⟨hw, hl⟩
  have hta : ∀ w ∈ K, b ≤ ψ w → w ∈ interior (seenMonomiallyLocus t a) ∩ interior (seenMonomiallyLocus t d) := fun w hw hl => ht ⟨hw, hl⟩
  have hea : ∀ w ∈ K, b ≤ ψ w → ψ w ≤ c → w ∈ interior {w | ModelsSeeEachOther s t w} := fun w hw h1 h2 => by
    exact (mem_germ_eqv_iff_mem_interior h s t w).1 (he ⟨⟨hw, h2⟩, h1⟩)
  obtain ⟨x', h1, h2'⟩ := exists_between hbc
  obtain ⟨y', h2, h3⟩ := exists_between h2'
  let C : Set (CubeNormSphere T i) := ((ψ ⁻¹' Ioi y' ∪ interior (seenMonomiallyLocus s a) ∩ interior (seenMonomiallyLocus s d)) ∩
    (ψ ⁻¹' Iio x' ∪ interior (seenMonomiallyLocus t a) ∩ interior (seenMonomiallyLocus t d))) ∩
    (ψ ⁻¹' Iio x' ∪ ψ ⁻¹' Ioi y' ∪ interior {w | ModelsSeeEachOther s t w})
  have hC : IsOpen C :=
    (((isOpen_Ioi.preimage hc).union (isOpen_interior.inter isOpen_interior)).inter
      ((isOpen_Iio.preimage hc).union (isOpen_interior.inter isOpen_interior))).inter
      (((isOpen_Iio.preimage hc).union (isOpen_Ioi.preimage hc)).union isOpen_interior)
  have hKC : ∀ w ∈ K, w ∈ C := by
    intro w hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h' : y' < ψ w
      · exact Or.inl h'
      · exact Or.inr (hsa w hw (by push Not at h'; exact h'.trans h3.le))
    · by_cases h' : ψ w < x'
      · exact Or.inl h'
      · exact Or.inr (hta w hw (by push Not at h'; exact h1.le.trans h'))
    · by_cases h' : ψ w < x'
      · exact Or.inl (Or.inl h')
      by_cases h'' : y' < ψ w
      · exact Or.inl (Or.inr h'')
      push Not at h' h''
      exact Or.inr (hea w hw (h1.le.trans h') (h''.trans h3.le))
  obtain ⟨r, hr⟩ := H i a d x' y' s t h2
  have sub : ∀ {S : Set (CubeNormSphere T i)} {w : CubeNormSphere T i}, w ∈ interior S → w ∈ S := fun e => interior_subset e
  have hr' : ∀ w ∈ C, (ψ w ≤ y' → ModelsSeeEachOther r s w) ∧ (x' ≤ ψ w → ModelsSeeEachOther r t w) := by
    intro w hw
    refine hr w (fun hl => ?_) (fun hl => ?_) (fun hl hl' => ?_)
    · rcases hw.1.1 with h' | h'
      · exact absurd hl (not_le.2 h')
      · exact ⟨sub (S := seenMonomiallyLocus s a) h'.1, sub (S := seenMonomiallyLocus s d) h'.2⟩
    · rcases hw.1.2 with h' | h'
      · exact absurd hl (not_le.2 h')
      · exact ⟨sub (S := seenMonomiallyLocus t a) h'.1, sub (S := seenMonomiallyLocus t d) h'.2⟩
    · rcases hw.2 with (h' | h') | h'
      · exact absurd hl (not_le.2 h')
      · exact absurd hl' (not_le.2 h')
      · exact sub (S := {w | ModelsSeeEachOther s t w}) h'
  have A : ∀ w ∈ K, ψ w < y' → w ∈ interior {w | ModelsSeeEachOther r s w} := fun w hw hl =>
    mem_interior.2 ⟨C ∩ ψ ⁻¹' Iio y', fun u hu => (hr' u hu.1).1 (le_of_lt hu.2),
      hC.inter (isOpen_Iio.preimage hc), hKC w hw, hl⟩
  have Bq : ∀ w ∈ K, x' < ψ w → w ∈ interior {w | ModelsSeeEachOther r t w} := fun w hw hl =>
    mem_interior.2 ⟨C ∩ ψ ⁻¹' Ioi x', fun u hu => (hr' u hu.1).2 (le_of_lt hu.2),
      hC.inter (isOpen_Ioi.preimage hc), hKC w hw, hl⟩
  have itrans : ∀ {r s t : CubeStableModel V tp B T i} {w}, w ∈ interior {w | ModelsSeeEachOther r s w} →
      w ∈ interior {w | ModelsSeeEachOther s t w} → w ∈ interior {w | ModelsSeeEachOther r t w} := fun {r s t w} e1 e2 =>
    interior_mono (fun u (hu : u ∈ {w | ModelsSeeEachOther r s w} ∩ {w | ModelsSeeEachOther s t w}) =>
      pointwiseEqv_trans h r s t u hu.1 hu.2) (by rw [interior_inter]; exact ⟨e1, e2⟩)
  have isymm : ∀ {s t : CubeStableModel V tp B T i} {w}, w ∈ interior {w | ModelsSeeEachOther s t w} →
      w ∈ interior {w | ModelsSeeEachOther t s w} :=
    fun {s t w} e => interior_mono (fun u hu => (pointwiseEqv_comm s t u).1 hu) e
  refine ⟨r, fun w hw => ?_, fun w hw => ?_⟩
  · refine (mem_germ_eqv_iff_mem_interior h r s w).2 ?_
    have hl : ψ w ≤ c := hw.2
    by_cases h' : ψ w < y'
    · exact A w hw.1 h'
    · push Not at h'
      exact itrans (Bq w hw.1 (h2.trans_le h')) (isymm (hea w hw.1 (h1.le.trans (h2.le.trans h')) hl))
  · refine (mem_germ_eqv_iff_mem_interior h r t w).2 ?_
    have hl : b ≤ ψ w := hw.2
    by_cases h' : x' < ψ w
    · exact Bq w hw.1 h'
    · push Not at h'
      exact itrans (A w hw.1 (h'.trans_lt h2)) (hea w hw.1 hl (h'.trans h2'.le))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableModelGluing
