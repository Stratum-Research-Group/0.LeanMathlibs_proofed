import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslatesInBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NonUnits
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem radicalIn_eq_nonUnitsIn (hB : SubalgebraSpecProperties k) {δ : Subalgebra k K} [IsDiscreteValuationRing δ] (hδ : IsLocalSubalgebra δ)
    {πz πδ : Set K} (hπδ : πδ = spanIn δ πz) (hsub : πz ⊆ nonUnitsIn δ) {h : K} (hh : h ∈ πz) (h0 : h ≠ 0) :
    radicalIn δ πδ = nonUnitsIn δ := by
  ext x
  constructor
  · rintro ⟨hx, n, hn⟩
    rw [hπδ, spanIn_idem] at hn
    have h1 : spanIn δ πz ⊆ nonUnitsIn δ := by
      rw [← hB.nonU_add hδ]; exact spanIn_mono hsub
    exact mem_nonUnitsIn_of_not_isUnitIn_pow hx (h1 hn).2
  · intro hx
    obtain ⟨n, a, ha, e⟩ := exists_pow_eq_mul_of_mem_nonUnitsIn hB (hsub hh).1 h0 hx
    refine ⟨hx.1, n, ?_⟩
    rw [e]
    exact mul_mem_spanIn ha (subset_spanIn _ _ (by rw [hπδ]; exact subset_spanIn _ _ hh))

theorem center_properties_descend_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) {W : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W) (ho : IsOpenIn V W)
    (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra k K} (hz : z ∈ V)
    (hξ : ξ ∈ V) (hw : w.HasCenterOn z) (hη : η.HasCenterOn ξ) :
    ξ ∈ spec z ∧
    (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧
    ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  have hMv := hM.var hW
  have hWv := hMv.1
  have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV hWv ho hz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨-, hgen⟩ := isGenericTranslate_wordExpansion_of_isGaussPoint hB hV hA hG hC hP c hVv hI hg hz hξ hw hη hl
  obtain ⟨τ, hτ, hmove⟩ := hA.word_hom l
  have hfun : (⇑τ : K → MvPowerSeries (wordExpansion l).σ K) = (wordExpansion l).τ := funext hτ
  have := (wordExpansion l).fin
  have hgenτ : IsGenericTranslate τ z ξ := by rw [hfun]; exact hgen
  have hzpt : IsPoint z := isPoint_of_mem hV hVv hz
  have hkz : Preserves τ z := by rw [hfun]; exact preserves_wordExpansion_of_isPresentationWordAt hA hC hVv hI hz hl
  have hzξ : z ≤ ξ := ((hV.gen hVv hz).1 hgen.1).2
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := hMv.2.2.2.1.1
  have hzW : z ∈ W := ho.1 hz
  have hξW : ξ ∈ W := ho.1 hξ
  obtain ⟨hπz, -, T, -, ⟨h0, hh0T, hh0ne⟩, hπT⟩ := hId.at_pt (isOpenIn_self hV hWv) hπW hzW
  have hh0 : h0 ∈ pullback F.X F.π z := by rw [hπT]; exact subset_spanIn _ _ hh0T
  have hπξ : pullback F.X F.π ξ = spanIn ξ (pullback F.X F.π z) := hId.gen hWv hπW hzW hξW hzξ
  have hpiC := hC.pi c hW ho hI
  have hkrad : ∀ p ∈ l, Preserves p.τ (radicalIn z (pullback F.X F.π z)) := fun p hp =>
    hKp.krad p.τ (hC.mapsCoeffsInto_of_isMember c hVv hI hz (isMember_of_isPresentationWordAt hl p hp)).1 hπz
      ((hpiC.2 z hz p (isMember_of_isPresentationWordAt hl p hp)).1)
  have hrad0 : (0 : K) ∈ radicalIn z (pullback F.X F.π z) :=
    ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hcoef : ∀ f ∈ pullback F.X F.π z, HasCoeffsIn (radicalIn z (pullback F.X F.π z)) (τ f) := fun f hf => by
    rw [hτ]
    exact hA.word_keeps l hrad0 hkrad f ⟨hπz hf, 1, by rw [pow_one]; exact subset_spanIn _ _ hf⟩
  obtain ⟨D1, -, -, D4⟩ := hGD τ z ξ (pullback F.X F.π) hmove hzpt hkz hgenτ hπz ⟨h0, hh0, hh0ne⟩ hπξ hcoef
  refine ⟨hgen.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨C⟩
    obtain ⟨c', -⟩ := D4 C
    exact ⟨c'⟩
  · rintro ⟨C, hCQ⟩
    obtain ⟨c', hr, hQ⟩ := D4 C
    refine ⟨c', fun a => ?_⟩
    rw [hQ, hCQ]
    constructor
    · intro H i
      have := H (Fin.cast hr i)
      simpa using this
    · intro H i
      exact H _
  · intro m hm
    obtain ⟨m', hm', hu, -⟩ := D1 m hm
    exact ⟨m', hm', hu⟩
  · intro f hf g hg hgf
    have hfδ : ∀ δ ∈ spec z, IsDiscreteValuationRing δ → f ∈ δ := by
      intro δ hδ hdvr
      have hzδ : z ≤ δ := (hB.spec_iff.mp hδ).2.1
      by_cases hu : IsUnitIn δ g
      · have e : f = g⁻¹ * (g * f) := by field_simp [hg.2.1]
        rw [e]
        exact δ.mul_mem hu.2.2 (hzδ hgf)
      · have hgN : g ∈ nonUnitsIn δ := ⟨hzδ hg.1, hu⟩
        have hδV : δ ∈ V := ((hV.gen hVv hz).1 hδ).1
        have hδloc : IsLocalSubalgebra δ := (hB.spec_iff.mp hδ).1
        have hsub : pullback F.X F.π z ⊆ nonUnitsIn δ := by
          intro x hx
          obtain ⟨-, n, hn⟩ := hg.2.2 hx
          obtain ⟨a, ha, e⟩ := exists_eq_mul_of_mem_spanIn_singleton hn
          exact mem_nonUnitsIn_of_not_isUnitIn_pow (hzδ (hπz hx)) (n := n) (by rw [e]; exact (mul_mem_nonUnitsIn (hzδ ha) hgN).2)
        have hπδ : pullback F.X F.π δ = spanIn δ (pullback F.X F.π z) := hId.gen hWv hπW hzW (ho.1 hδV) hzδ
        have hrad : radicalIn δ (pullback F.X F.π δ) = nonUnitsIn δ := radicalIn_eq_nonUnitsIn hB hδloc hπδ hsub hh0 hh0ne
        have hinv : IsInvariantPoint c δ := hS.minimal c hVv hI hpiC.1 hδV hrad
        have hkS : Preserves (wordExpansion l).τ (nonUnitsIn δ ∩ (z : Set K)) :=
          hA.word_keeps l ⟨⟨δ.zero_mem, fun h => h.2.1 rfl⟩, z.zero_mem⟩ (fun p hp => by
            have hm := isMember_of_isPresentationWordAt hl p hp
            have hkz' := (hC.mapsCoeffsInto_of_isMember c hVv hI hz hm).1
            have hkd := hinv p (hS.mem_up c hVv hz hδloc hzδ hm)
            intro f hf d
            exact ⟨hkd f hf.1 d, hkz' f hf.2 d⟩)
        have hnot : ∀ b ∈ nonUnitsIn δ ∩ (z : Set K), ¬ IsUnitIn ξ b := by
          intro b hb hbu
          obtain ⟨d, hd⟩ := (hgen.2 b hb.2).1 hbu
          exact (hkS b hb d).1.2 (isUnitIn_mono hzδ hd)
        have hξδ : ξ ≤ δ := by
          intro x hx
          obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.mp hgen.1).2.2 x hx
          have hbδ : IsUnitIn δ b := by
            by_contra hn
            exact hnot b ⟨⟨hzδ hb, hn⟩, hb⟩ hbu
          rw [div_eq_mul_inv]
          exact δ.mul_mem (hzδ ha) hbδ.2.2
        exact hξδ hf
    exact (hKr.mem hzpt).2 hfδ
  · intro J hJ hpr
    obtain ⟨g, hg⟩ := hpr
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ.1 hz
    have hkJ : Preserves τ (J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hJspan]; exact Submodule.zero_mem _)
        (fun p hp => hJ.2 z hz p (isMember_of_isPresentationWordAt hl p hp))
    have hJξ : spanIn ξ (J z) = spanIn ξ {g} := by rw [← hId.gen hVv hJ.1 hz hξ hzξ, hg]
    obtain ⟨g', -, hg'⟩ := hKp.exists_eq_span_singleton_of_isGenericTranslate τ hmove hzpt hkz hgenτ hJz hJspan hkJ hJξ
    exact ⟨g', hg'⟩
  · intro J hJ h1
    have hEqv : IsEquivariant c V := (hC.isEquivariant_and_blowup_of_isStable c hVv hI hJ).1
    have hsi := (hS.icl_rad c hVv hI hEqv hJ).1
    obtain ⟨hIz, hIspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hsi.1 hz
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ.1 hz
    have hkI : Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hIspan]; exact Submodule.zero_mem _)
        (fun p hp => hsi.2 z hz p (isMember_of_isPresentationWordAt hl p hp))
    have hJI : J z ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z := fun x hx => (hIc.span (R := z) (I := J z)).2.2.1 (subset_spanIn _ _ hx)
    have hsp : spanIn ξ (z : Set K) ⊆ spanIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z) := by
      have h1' : (1 : K) ∈ spanIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z) := by
        rw [hId.gen hVv hJ.1 hz hξ hzξ] at h1
        exact spanIn_mono hJI h1
      intro y hy
      have hyξ : y ∈ ξ := spanIn_subset_self_of_subset (fun x hx => hzξ hx) hy
      have := mul_mem_spanIn hyξ h1'
      rwa [mul_one] at this
    have hzI := hKp.ff τ hmove hzpt hkz hgenτ hIz subset_rfl hIspan (spanIn_self z) hkI hkz hsp
    have h1I : (1 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (J z) := hzI z.one_mem
    obtain ⟨-, n, hn⟩ := hIc.sub (R := z) (I := J z) (hB.pt hzpt).2.1 hJz h1I
    rw [one_pow, hJspan] at hn
    exact hn

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
