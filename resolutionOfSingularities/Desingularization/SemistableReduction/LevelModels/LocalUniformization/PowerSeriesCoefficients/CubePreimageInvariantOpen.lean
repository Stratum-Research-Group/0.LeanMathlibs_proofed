import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PullbackIdealHomogeneousSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace CubePreimageInvariantOpen
theorem isOpenSubspace_self {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hV : VarietyProperties vk) {W : ModelSpace vk K}
    (hW : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, hA, h1, h2⟩ := hV.pt hW hR
    exact ⟨A, hA, h1, h2⟩⟩

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_finite_homogeneous_generators_pullbackIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hG : GradedSubalgebraProperties vk) (hI : IdealSheafProperties vk) (i : K →ₐ[k] K')
    {j j' : ℕ} {G : TorusGrading vk K j} {G' : TorusGrading vk K' j'} {Y : ModelSpace vk K} {W' : ModelSpace vk K'} {I : IdealSheaf vk K}
    (hY : IsSeparatedVariety Y) (hW : IsSeparatedVariety W') (hYi : G.IsCoveredByHomogeneousCharts Y) (hWi : G'.IsCoveredByHomogeneousCharts W') (hIi : IsCoherentIdealSheaf Y I)
    (hII : G.IsHomogeneousIdeal Y I) (hhom : ∀ f, IsHomogeneous G f → IsHomogeneous G' (i f))
    (hdom : ∀ z ∈ W', ∃ y ∈ Y, Dominates z (y.map (i.restrictScalars vk.integer))) :
    ∀ z ∈ W', ∃ (A : Subalgebra vk.integer K') (S : Set K'), GlobalPrincipalization.IsAffineChart A ∧ G'.IsHomogeneousSubalgebra A ∧ z ∈ spec A ∧ spec A ⊆ W' ∧ S.Finite ∧ IsGeneratedOn A (pullbackIdeal i Y I) S ∧
      (∀ f ∈ S, IsHomogeneous G' f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro z hz
  obtain ⟨y, hy, hdy⟩ := hdom z hz
  obtain ⟨C, hC, hCi, hyC, hCY⟩ := hYi y hy
  obtain ⟨S₀, hS₀f, hgen, hShom, hS0, hSne⟩ := hI.inv_fin hIi hII hC hCi hCY
  obtain ⟨T₀, hT₀f, hT₀h, hCT⟩ := hG.gens hCi hC.1
  obtain ⟨A₀, hA₀, hA₀i, hzA₀, hA₀W⟩ := hWi z hz
  set B₀ : Subalgebra vk.integer K' := Algebra.adjoin vk.integer (i '' T₀) with hB₀
  have hB₀i : G'.IsHomogeneousSubalgebra B₀ := by
    have := hG.adjoin (isHomogeneousSubalgebra_bot G') (S := i '' T₀) (by rintro _ ⟨t, ht, rfl⟩; exact hhom t (hT₀h t ht))
    rwa [adjoin_bot_union] at this
  have hB₀fg : B₀.FG := by
    classical
    refine ⟨(hT₀f.image i).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have hCy : C ≤ y := le_of_mem_spec hB hyC
  have hCmap : C.map (i.restrictScalars vk.integer) = B₀ := by
    rw [hCT, AlgHom.map_adjoin]; rfl
  have hB₀z : B₀ ≤ z := by
    rw [← hCmap]
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_of_dominates_map i hdy (hCy hx)
  obtain ⟨f, hfA, hfh, hfU, hB₀A⟩ := hG.spread hA₀i hB₀i hB₀fg hzA₀ hB₀z
  have hf0 : f ≠ 0 := hfU.2.1
  obtain ⟨hAc, hAspec⟩ := hB.away_chart hA₀ hfA hf0
  have hAsub : spec (away A₀ f) ⊆ W' := by
    rw [hAspec]; exact fun R hR => hA₀W hR.1
  have hCA : ∀ x ∈ C, i x ∈ away A₀ f := fun x hx => hB₀A (hCmap ▸ ⟨x, hx, rfl⟩)
  refine ⟨away A₀ f, i '' S₀, hAc, ?_, ?_, hAsub, hS₀f.image i, ⟨?_, ?_⟩, ?_, ?_, hSne.image i⟩
  · have hfi : IsHomogeneous G' f⁻¹ := by
      obtain ⟨l, hl⟩ := hfh; exact ⟨-l, G'.inv l f hl⟩
    exact hG.adjoin hA₀i (S := {f⁻¹}) (by rintro g rfl; exact hfi)
  · rw [hAspec]; exact ⟨hzA₀, hfU⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hCA s (hgen.1 hs)
  · intro R hR
    have hRW := hAsub hR
    have hRl := isLocalSubalgebra_of_mem hB hV hW hRW
    have hAR : away A₀ f ≤ R := le_of_mem_spec hB hR
    have hCR : C ≤ R.comap (i.restrictScalars vk.integer) := fun x hx => hAR (hCA x hx)
    obtain ⟨y₁, ⟨hy₁C, hdy₁⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hRl) hCR
    obtain ⟨yR, hyR, hdyR⟩ := hdom R hRW
    have hy₁Y : y₁ ∈ Y := hCY hy₁C
    have heq : y₁ = yR :=
      hV.dom_eq hY hy₁Y hyR (isLocalSubalgebra_comap i hRl) hdy₁ (dominates_comap_of_dominates_map i hdyR)
    subst heq
    rw [pullbackIdeal_eq_span_image hV i hY I hRl hy₁Y hdyR, hgen.2 y₁ hy₁C]
    exact span_image_span i (fun x hx => hdyR.1 ⟨x, hx, rfl⟩) S₀
  · rintro _ ⟨s, hs, rfl⟩; exact hhom s (hShom s hs)
  · rintro _ ⟨s, hs, rfl⟩ h0
    exact hS0 s hs (i.toRingHom.injective (by simpa using h0))
end
end CubePreimageInvariantOpen

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreimageInvariantOpen

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubePreimageInvariantOpen (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hG : GradedSubalgebraProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk)
    (hCubeBlowupLiesOverBlowup : CubeBlowupLiesOverBlowup vk) (hQP : CubePullbackIdeals vk) : CubePreimageInvariantOpen vk := by
  intro A B i ι _ v N hc s V hs hVo hVi J' hJ' V'
  have hQV : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  obtain ⟨σ, hσ⟩ := hc.wt
  have hhom : ∀ f, IsHomogeneous A.F.G f → IsHomogeneous B.F.G (i f) := by
    rintro f ⟨l, hf⟩
    exact ⟨_, by simpa using hσ l 0 f hf⟩
  have hvh : ∀ a, IsHomogeneous B.F.G (v a) := by
    classical
    intro a
    have := hσ 0 (Pi.single a 1) 1 A.F.G.one
    rw [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [hb]),
      Pi.single_eq_same, zpow_one] at this
    exact ⟨_, this⟩
  have hXv : IsSeparatedVariety A.variety := A.F.var
  obtain ⟨hYv, -, -, hYi⟩ := hN.var hXv hs.1
  have hYinv := hYi A.F.G A.F.inv hs.2.1
  have hXe : B.variety = cubeModelSpace i A.F.X A.F.π v N := hc.X_eq
  obtain ⟨-, hPs⟩ := hQP i ι v N A.F hQV A.pp
  obtain ⟨hPi, -, hPG⟩ := hPs s hs.1
  obtain ⟨-, hPinv⟩ := hPG B.F.G hhom hvh
  have hPinv' := hPinv hs.2.1
  rw [← hXe] at hPi hPinv'
  have hBv : IsSeparatedVariety B.variety := B.F.var
  have hMi : IsCoherentIdealSheaf B.variety (idealMul (pullbackIdeal i A.variety s) J') := (hI.ops hPi hJ'.1).1
  have hMinv : B.F.G.IsHomogeneousIdeal B.variety (idealMul (pullbackIdeal i A.variety s) J') := (hI.ops_inv hPi hPinv' hJ'.2.1).1
  obtain ⟨hWv, -, -, hWi⟩ := hN.var hBv hMi
  have hWinv := hWi B.F.G B.F.inv hMinv
  have hdom : ∀ z ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J'), ∃ y ∈ normalizedBlowup A.variety s, Dominates z (y.map (i.restrictScalars vk.integer)) := by
    intro z hz
    obtain ⟨hW1v, hW1m, -, -⟩ := hN.var hBv hPi
    have hJ1 := (hI.pull_idl hBv (isOpenSubspace_self hV hW1v) hW1m.1 hJ'.1).1
    rw [(hN2.mul hBv hPi hJ'.1).1] at hz
    obtain ⟨-, hm, -, -⟩ := hN.var hW1v hJ1
    obtain ⟨z', hz', hdz⟩ := hm.1 z hz
    rw [hXe] at hz'
    obtain ⟨y, hy, hdy, -⟩ := hCubeBlowupLiesOverBlowup i ι v N A.F hQV A.pp s hs z' hz'
    exact ⟨y, hy, dominates_trans hdz hdy⟩
  by_cases hne : V.Nonempty
  swap
  · refine ⟨⟨fun z hz => hz.1, fun z hz => ?_⟩, fun z hz => ?_⟩ <;>
      obtain ⟨y, hy, -⟩ := hz.2 <;> exact absurd ⟨y, hy⟩ hne
  set Iy : IdealSheaf vk A.K := fun R => {f | f ∈ R ∧ ∀ R' ∈ normalizedBlowup A.variety s, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'} with hIy
  have hcpl : (∀ R ∈ normalizedBlowup A.variety s, (1 : A.K) ∈ Iy R ↔ R ∈ V) ∧
      ∃ Jy, IsCoherentIdealSheaf (normalizedBlowup A.variety s) Jy ∧ A.F.G.IsHomogeneousIdeal (normalizedBlowup A.variety s) Jy ∧ ∀ R ∈ normalizedBlowup A.variety s, radical R (Jy R) = Iy R :=
    ⟨(hI.compl hYv hVo hne).2.1, ((hI.compl hYv hVo hne).2.2 A.F.G hYinv hVi).2⟩
  obtain ⟨hIy1, Jy, hIi, hIinv, hrad⟩ := hcpl
  have hJI : ∀ R ∈ normalizedBlowup A.variety s, Jy R ⊆ Iy R := by
    intro R hR f hf
    rw [← hrad R hR]
    exact ⟨(hI.at_pt (isOpenSubspace_self hV hYv) hIi hR).1 hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hI1 : ∀ R ∈ normalizedBlowup A.variety s, (1 : A.K) ∈ Jy R ↔ R ∈ V := by
    intro R hR
    rw [← hIy1 R hR]
    refine ⟨fun h => hJI R hR h, fun h => ?_⟩
    rw [← hrad R hR] at h
    obtain ⟨-, n, hn⟩ := h
    rw [one_pow, (hI.at_pt (isOpenSubspace_self hV hYv) hIi hR).2.1] at hn
    exact hn
  have hloc := exists_finite_homogeneous_generators_pullbackIdeal hB hV hG hI i hYv hWv hYinv hWinv hIi hIinv hhom hdom
  have hI'i : IsCoherentIdealSheaf (normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J')) (pullbackIdeal i (normalizedBlowup A.variety s) Jy) := by
    apply hI.loc
    intro z hz
    obtain ⟨A', S, h1, -, h3, -, hSf, h5, -, h7, h8⟩ := hloc z hz
    obtain ⟨f, hf⟩ := h8
    exact ⟨A', S, h1, h3, hSf, h5, f, hf, h7 f hf⟩
  have hI'inv : B.F.G.IsHomogeneousIdeal (normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J')) (pullbackIdeal i (normalizedBlowup A.variety s) Jy) := by
    apply hI.inv_loc
    intro z hz
    obtain ⟨A', S, h1, h2, h3, -, -, h5, h6, -, -⟩ := hloc z hz
    exact ⟨A', S, h1, h2, h3, h5, h6⟩
  obtain ⟨ho, -, hinv⟩ := hI.unit_open (isOpenSubspace_self hV hWv) hI'i
  have hEq : V' = {R ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J') | (1 : B.K) ∈ pullbackIdeal i (normalizedBlowup A.variety s) Jy R} := by
    ext z
    constructor
    · rintro ⟨hzW, y, hyV, hd⟩
      refine ⟨hzW, Submodule.subset_span ⟨y, hVo.1 hyV, hd, 1, (hI1 y (hVo.1 hyV)).mpr hyV, (map_one i).symm⟩⟩
    · rintro ⟨hzW, h1⟩
      refine ⟨hzW, ?_⟩
      by_contra hno'
      have hno : ∀ y ∈ V, ¬ Dominates z (y.map (i.restrictScalars vk.integer)) := fun y hy hd => hno' ⟨y, hy, hd⟩
      have hzl := isLocalSubalgebra_of_mem hB hV hWv hzW
      have hsub : {g | ∃ R ∈ normalizedBlowup A.variety s, Dominates z (R.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ Jy R, g = i f} ⊆ nonunitsIn z := by
        rintro _ ⟨R, hR, hdR, f, hf, rfl⟩
        have hRV : R ∉ V := fun h => hno R h hdR
        exact apply_mem_nonunitsIn_of_dominates_map i hdR ((hJI R hR hf).2 R hR le_rfl hRV)
      have h1' : (1 : B.K) ∈ nonunitsIn z := by
        rw [← hB.nonU_add hzl]
        exact (Submodule.span_mono hsub : _ ≤ _) h1
      exact h1'.2 ⟨z.one_mem, one_ne_zero, by simp [z.one_mem]⟩
  rw [hEq]
  exact ⟨ho, hinv B.F.G hWinv hI'inv⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
