import Desingularization.SemistableReduction.SeriesFamilies.GaussCenter
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussFormulaNormalizedBlowup
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussCenter_mem_spec_and_descends (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hKp : CoeffPreservationProperties k) (hKr : KrullProperty k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hW : F.IsNormalizedBlowupModel W) (ho : Desingularization.LogRegularModels.IsOpenSubspace V W)
    (hI : F.G.IsCoveredByInvariantCharts V) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra k K} (hz : z ∈ V)
    (hξ : ξ ∈ V) (hw : w.HasCenter z) (hη : η.HasCenter ξ) :
    ξ ∈ Desingularization.LogRegularModels.spec z ∧
    (Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z) ∧ (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) z) ∧
    (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ, ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, Desingularization.LogRegularModels.IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧
    ∀ J, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  have hMv := hM.var hW
  have hWv := hMv.1
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV hWv ho hz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨-, hgen⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussFormula_and_isGenericTranslate hB hV hA hG hC hP c hVv hI hg hz hξ hw hη hl
  obtain ⟨τ, hτ, hmove⟩ := hA.word_hom l
  have hfun : (⇑τ : K → MvPowerSeries (composeList l).σ K) = (composeList l).τ := funext hτ
  have := (composeList l).fin
  have hgenτ : IsGenericTranslate τ z ξ := by rw [hfun]; exact hgen
  have hzpt : IsPoint z := isPoint_of_mem hV hVv hz
  have hkz : PreservesCoeffs τ z := by rw [hfun]; exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.preservesCoeffs_composeList_of_isPresentationWordAt hA hC hVv hI hz hl
  have hzξ : z ≤ ξ := ((hV.gen hVv hz).1 hgen.1).2
  have hπW : Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.pullback F.X F.π) := hMv.2.2.2.1.1
  have hzW : z ∈ W := ho.1 hz
  have hξW : ξ ∈ W := ho.1 hξ
  obtain ⟨hπz, -, T, -, ⟨h0, hh0T, hh0ne⟩, hπT⟩ := hId.at_pt (isOpenIn_self hV hWv) hπW hzW
  have hh0 : h0 ∈ Desingularization.LogRegularModels.pullback F.X F.π z := by rw [hπT]; exact subset_span _ _ hh0T
  have hπξ : Desingularization.LogRegularModels.pullback F.X F.π ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.pullback F.X F.π z) := hId.gen hWv hπW hzW hξW hzξ
  have hpiC := hC.pi c hW ho hI
  have hkrad : ∀ p ∈ l, PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z)) := fun p hp =>
    hKp.krad p.τ (hC.mapsCoeffsInto_of_isMember c hVv hI hz (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp)).1 hπz
      ((hpiC.2 z hz p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp)).1)
  have hrad0 : (0 : K) ∈ Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z) :=
    ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hcoef : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z)) (τ f) := fun f hf => by
    rw [hτ]
    exact hA.word_keeps l hrad0 hkrad f ⟨hπz hf, 1, by rw [pow_one]; exact subset_span _ _ hf⟩
  obtain ⟨D1, -, -, D4⟩ := hGD τ z ξ (Desingularization.LogRegularModels.pullback F.X F.π) hmove hzpt hkz hgenτ hπz ⟨h0, hh0, hh0ne⟩ hπξ hcoef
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
    have hfδ : ∀ δ ∈ Desingularization.LogRegularModels.spec z, IsDiscreteValuationRing δ → f ∈ δ := by
      intro δ hδ hdvr
      have hzδ : z ≤ δ := (hB.spec_iff.mp hδ).2.1
      by_cases hu : Desingularization.LogRegularModels.IsUnitIn δ g
      · have e : f = g⁻¹ * (g * f) := by field_simp [hg.2.1]
        rw [e]
        exact δ.mul_mem hu.2.2 (hzδ hgf)
      · have hgN : g ∈ Desingularization.LogRegularModels.nonUnits δ := ⟨hzδ hg.1, hu⟩
        have hδV : δ ∈ V := ((hV.gen hVv hz).1 hδ).1
        have hδloc : IsLocalSubalgebra δ := (hB.spec_iff.mp hδ).1
        have hsub : Desingularization.LogRegularModels.pullback F.X F.π z ⊆ Desingularization.LogRegularModels.nonUnits δ := by
          intro x hx
          obtain ⟨-, n, hn⟩ := hg.2.2 hx
          obtain ⟨a, ha, e⟩ := exists_eq_mul_of_mem_span_singleton hn
          exact mem_nonUnits_of_not_isUnitIn_pow (hzδ (hπz hx)) (n := n) (by rw [e]; exact (mul_mem_nonUnits (hzδ ha) hgN).2)
        have hπδ : Desingularization.LogRegularModels.pullback F.X F.π δ = Desingularization.LogRegularModels.spanIn δ (Desingularization.LogRegularModels.pullback F.X F.π z) := hId.gen hWv hπW hzW (ho.1 hδV) hzδ
        have hrad : Desingularization.LogRegularModels.radical δ (Desingularization.LogRegularModels.pullback F.X F.π δ) = Desingularization.LogRegularModels.nonUnits δ := radical_span_eq_nonUnits hB hδloc hπδ hsub hh0 hh0ne
        have hinv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsInvariantPoint c δ := hS.minimal c hVv hI hpiC.1 hδV hrad
        have hkS : PreservesCoeffs (composeList l).τ (Desingularization.LogRegularModels.nonUnits δ ∩ (z : Set K)) :=
          hA.word_keeps l ⟨⟨δ.zero_mem, fun h => h.2.1 rfl⟩, z.zero_mem⟩ (fun p hp => by
            have hm := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp
            have hkz' := (hC.mapsCoeffsInto_of_isMember c hVv hI hz hm).1
            have hkd := hinv p (hS.mem_up c hVv hz hδloc hzδ hm)
            intro f hf d
            exact ⟨hkd f hf.1 d, hkz' f hf.2 d⟩)
        have hnot : ∀ b ∈ Desingularization.LogRegularModels.nonUnits δ ∩ (z : Set K), ¬ Desingularization.LogRegularModels.IsUnitIn ξ b := by
          intro b hb hbu
          obtain ⟨d, hd⟩ := (hgen.2 b hb.2).1 hbu
          exact (hkS b hb d).1.2 (isUnitIn_mono hzδ hd)
        have hξδ : ξ ≤ δ := by
          intro x hx
          obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.mp hgen.1).2.2 x hx
          have hbδ : Desingularization.LogRegularModels.IsUnitIn δ b := by
            by_contra hn
            exact hnot b ⟨⟨hzδ hb, hn⟩, hb⟩ hbu
          rw [div_eq_mul_inv]
          exact δ.mul_mem (hzδ ha) hbδ.2.2
        exact hξδ hf
    exact (hKr.mem hzpt).2 hfδ
  · intro J hJ hpr
    obtain ⟨g, hg⟩ := hpr
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ.1 hz
    have hkJ : PreservesCoeffs τ (J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hJspan]; exact Submodule.zero_mem _)
        (fun p hp => hJ.2 z hz p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp))
    have hJξ : Desingularization.LogRegularModels.spanIn ξ (J z) = Desingularization.LogRegularModels.spanIn ξ {g} := by rw [← hId.gen hVv hJ.1 hz hξ hzξ, hg]
    obtain ⟨g', -, hg'⟩ := hKp.exists_eq_span_singleton_of_isGenericTranslate τ hmove hzpt hkz hgenτ hJz hJspan hkJ hJξ
    exact ⟨g', hg'⟩
  · intro J hJ h1
    have hEqv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V := (hC.eqv_of_inv_blowup c hVv hI hJ).1
    have hsi := (hS.icl_rad c hVv hI hEqv hJ).1
    obtain ⟨hIz, hIspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hsi.1 hz
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ.1 hz
    have hkI : PreservesCoeffs τ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hIspan]; exact Submodule.zero_mem _)
        (fun p hp => hsi.2 z hz p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp))
    have hJI : J z ⊆ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J z := fun x hx => (hIc.span (R := z) (I := J z)).2.2.1 (subset_span _ _ hx)
    have hsp : Desingularization.LogRegularModels.spanIn ξ (z : Set K) ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J z) := by
      have h1' : (1 : K) ∈ Desingularization.LogRegularModels.spanIn ξ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J z) := by
        rw [hId.gen hVv hJ.1 hz hξ hzξ] at h1
        exact span_mono hJI h1
      intro y hy
      have hyξ : y ∈ ξ := span_subset_of_subset (fun x hx => hzξ hx) hy
      have := mul_mem_span hyξ h1'
      rwa [mul_one] at this
    have hzI := hKp.ff τ hmove hzpt hkz hgenτ hIz subset_rfl hIspan (span_coe_self z) hkI hkz hsp
    have h1I : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal z (J z) := hzI z.one_mem
    obtain ⟨-, n, hn⟩ := hIc.sub (R := z) (I := J z) (hB.pt hzpt).2.1 hJz h1I
    rw [one_pow, hJspan] at hn
    exact hn

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
