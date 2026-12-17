import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AffineChartBallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogCoordSystemNonvanishing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinConstants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {vk}

theorem closure_union_image_eq_of_subset {K : Type u} [Field K] [Algebra k K] {L L' : Subfield K} {Cs Cs' : Finset k}
    (h : Subfield.closure ((L : Set K) ∪ algebraMap k K '' (Cs : Set k)) =
      Subfield.closure ((L' : Set K) ∪ algebraMap k K '' (Cs : Set k))) (hCC : Cs ⊆ Cs') :
    Subfield.closure ((L : Set K) ∪ algebraMap k K '' (Cs' : Set k)) =
      Subfield.closure ((L' : Set K) ∪ algebraMap k K '' (Cs' : Set k)) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact closure_union_image_mono L' hCC (h ▸ Subfield.subset_closure (Or.inl hx))
    · exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  · rw [Subfield.closure_le]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact closure_union_image_mono L hCC (h.symm ▸ Subfield.subset_closure (Or.inl hx))
    · exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)

theorem coeff_changeOfParameters_mem_of_mem {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K')
    (hv : IsPureTranscendentalGeneratedBy i ![T]) (π : IdealSheaf vk K) (y : Subalgebra vk.integer K) {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk K σ) (p p' : LocalPresentation vk K') (e : Fin p.N ≃ σ) (hL : IsLogCoordSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e)
    (G : Fin p.N → MvPowerSeries (Fin p'.N) K') (hG0 : ∀ a, constantCoeff (G a) = 0)
    (hG : ∀ f, p'.τ f = subst G (p.τ f)) (K₀ : Subfield K') (hTK : T ∈ K₀) (hxK : ∀ a, i (x (e a)) ∈ K₀)
    (hp' : ∀ f ∈ K₀, ∀ d, coeff d (p'.τ f) ∈ K₀) : ∀ a d, coeff d (G a) ∈ K₀ := by
  classical
  intro a d
  have ha : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have hT0 : T ≠ 0 := BallTranslations.ne_zero_of_isPureTranscendentalGeneratedBy i T hv
  have h := hG (i (x (e a)))
  have hpd := hp' _ (hxK a) d
  rw [hb.2 a] at h
  split_ifs at h with hε
  · have hy0 : i (x (e a)) ≠ 0 := BallTranslations.map_ne_zero_of_isLogCoordSystem i π y x ε τ₀ hL (e a) hε
    rw [subst_mul ha, subst_add ha, subst_mul ha, subst_C, subst_C, subst_X ha,
      ← map_one (MvPowerSeries.C (σ := Fin p.N) (R := K')), subst_C, map_one] at h
    have hc := congrArg (coeff d) h
    rw [coeff_C_mul, map_add, coeff_one, coeff_C_mul] at hc
    have e1 : coeff d (G a) = (coeff d (p'.τ (i (x (e a)))) / i (x (e a)) - (if d = 0 then 1 else 0)) / T := by
      rw [hc]; field_simp; ring
    rw [e1]
    refine div_mem (sub_mem (div_mem hpd (hxK a)) ?_) hTK
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [subst_add ha, subst_mul ha, subst_C, subst_C, subst_X ha] at h
    have hc := congrArg (coeff d) h
    rw [map_add, coeff_C, coeff_C_mul] at hc
    have e1 : coeff d (G a) = (coeff d (p'.τ (i (x (e a)))) - (if d = 0 then i (x (e a)) else 0)) / T := by
      rw [hc]; field_simp; ring
    rw [e1]
    refine div_mem (sub_mem hpd ?_) hTK
    split_ifs
    · exact hxK a
    · exact zero_mem _

end

theorem existsBallPresentationFamily_of_carrierOfBall (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hBallPresentationProperties : BallPresentationProperties vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) (hSA : CoeffSpanProperties vk)
    (hCF : CubeProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hBA : CarrierOfBall vk) : ExistsBallFamily vk := by
  intro A B i T N s V C c J' h H
  have hv := isPureTranscendentalGeneratedBy_of_isCubeInOneVariable h.cube
  choose A' p hzA' hA'c hA'X hT hAlg hGrp hR₁ hP using
    fun (z : C.X) => exists_affineChart_ballPresentation h hB hVar hIdealSheafProperties hNormalizedBlowupProperties hBallPresentationProperties hTL hSA hCF hGC hBA H z.2
  obtain ⟨S, hSfin, hScov⟩ := hVar.subcover (fun z : C.X => spec (A' z)) C.var
    (fun z => ⟨hA'X z, fun R hR => ⟨A' z, hA'c z, hR, subset_rfl⟩⟩)
  have := hSfin.to_subtype
  let eqv := Finite.equivFin S
  let idx : Fin (Nat.card S) → C.X := fun l => (eqv.symm l).1
  have hcompat : ∀ l l', ∀ R ∈ spec (A' (idx l)) ∩ spec (A' (idx l')), (p (idx l)).T = (p (idx l')).T ∧
      ∃ cc, IsChangeOfParameters R cc ∧ ∀ f, (p (idx l')).τ f = subst cc ((p (idx l)).τ f) := by
    intro l l' R ⟨hRl, hRl'⟩
    refine ⟨(hT _).trans (hT _).symm, ?_⟩
    have hRX := hA'X _ hRl
    obtain ⟨y', hy', hdom'⟩ := h.ov R hRX
    obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ R hRl y' hy' hdom'
    obtain ⟨σ', _, x', ε', τ₀', e', hL', hb'⟩ := hP _ R hRl' y' hy' hdom'
    obtain ⟨hPt', -, -⟩ := isPoint_and_boundaryIdeal_subset_of_mem h hIdealSheafProperties hy'
    obtain ⟨hEK, hEK'⟩ := essFiniteType_of_isPureTranscendentalGeneratedBy i hv hPt'
    exact hBallPresentationProperties.rel i T A.boundaryIdeal y' R x ε τ₀ x' ε' τ₀' _ _ e e' hv hEK hEK' hL hL' hb hb' hdom'.1 (T_mem_of_mem_variety h hCF hRX)
  let m : PresentationFamily C.X :=
    { ι := Fin (Nat.card S), fin := inferInstance, A := fun l => A' (idx l), p := fun l => p (idx l),
      chart := fun l => ⟨hA'c _, hA'X _, hAlg _, hGrp _⟩,
      cover := by
        intro R hR
        have hR' : R ∈ ⋃ z, spec (A' z) := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hzA' _⟩
        rw [hScov] at hR'
        obtain ⟨z, hzS, hRz⟩ := Set.mem_iUnion₂.1 hR'
        refine ⟨eqv ⟨z, hzS⟩, ?_⟩
        show R ∈ spec (A' (eqv.symm (eqv ⟨z, hzS⟩)).1)
        rw [eqv.symm_apply_apply]; exact hRz,
      compat := hcompat }
  refine ⟨m, fun l => hT _, ?_, ?_⟩
  rotate_left
  intro z hz q hq
  obtain ⟨l, rfl, R₀, hR₀, hdomz⟩ := hq
  have hzl : z ∈ spec (A' (idx l)) := by
    have := hVar.dom_eq C.var hz (hA'X _ hR₀) (isLocalSubalgebra_of_mem_variety hB hVar hz) ⟨le_rfl, subset_rfl⟩ hdomz
    rw [this]; exact hR₀
  refine ⟨⟨hR₁ _, ?_⟩, fun y hy hdom => hP _ z hzl y hy hdom⟩
  obtain ⟨y', hy', hdom'⟩ := h.ov z hz
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP _ z hzl y' hy' hdom'
  obtain ⟨hPt, hπ, hne⟩ := isPoint_and_boundaryIdeal_subset_of_mem h hIdealSheafProperties hy'
  obtain ⟨p'', hbp, cc, hcc, heq⟩ := exists_isBallPresentation_isChangeOfParameters hBallPresentationProperties hTL i hv A.boundaryIdeal (h.good y' hy') hPt hπ hne hdom'.1
    (T_mem_of_mem_variety h hCF hz) hL hb
  exact ⟨y', hy', hdom', p'', hbp, cc, hcc, heq⟩
  classical
  obtain ⟨L₀, hL₀, -⟩ := c.lev
  choose L hL hLk using fun l : m.ι => (m.p l).lev
  choose Cl hCl _hCl' using fun l : m.ι => exists_adjoin_constants_eq_and_isFieldOfDefinition hL₀ (hL l)
  obtain ⟨CT, -, hCT⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hL₀ {T}
  have hball : ∀ l : m.ι, ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool) (τ₀ : PowerSeriesHom vk A.K σ)
      (e : Fin (m.p l).N ≃ σ) (y : Subalgebra vk.integer A.K), IsLogCoordSystem A.boundaryIdeal y x ε τ₀ ∧ IsBallTranslation i x ε T (m.p l) e := by
    intro l
    obtain ⟨y', hy', hdom'⟩ := h.ov (idx l).1 (hA'X _ (hzA' (idx l)))
    obtain ⟨σ, hσ, x, ε, τ₀, e, hLs, hb⟩ := hP (idx l) (idx l).1 (hzA' _) y' hy' hdom'
    exact ⟨σ, hσ, x, ε, τ₀, e, y', hLs, hb⟩
  choose σ hσ x ε τ₀ e y hLS hBl using hball
  let Hs : Finset B.K := Finset.univ.biUnion fun l : m.ι => Finset.univ.image fun a => i (x l (e l a))
  obtain ⟨CH, -, hCH⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hL₀ Hs
  let Cs : Finset k := Finset.univ.biUnion Cl ∪ CT ∪ CH
  refine ⟨Subfield.closure ((L₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)), isFieldOfDefinition_adjoin_finset_constants hL₀ Cs, ?_, ?_, ?_⟩
  · exact closure_union_image_mono L₀ (by intro a ha; exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))) (hCT T (Finset.mem_singleton_self T))
  · intro l
    rw [closure_union_image_eq_of_subset (hCl l) (fun a ha => by simp only [Cs, Finset.mem_union, Finset.mem_biUnion]; exact Or.inl (Or.inl ⟨l, Finset.mem_univ _, ha⟩))]
    exact coeff_mem_adjoin_constants_of_coeff_mem (m.p l).τ (m.p l).id0 (hLk l) _
  · intro l l' R hR
    obtain ⟨-, cc, hcc, hcceq⟩ := hcompat l l' R hR
    have hkeep' : ∀ f ∈ Subfield.closure ((L₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)), ∀ d,
        coeff d ((m.p l').τ f) ∈ Subfield.closure ((L₀ : Set B.K) ∪ algebraMap k B.K '' (Cs : Set k)) := by
      rw [closure_union_image_eq_of_subset (hCl l') (fun a ha => by simp only [Cs, Finset.mem_union, Finset.mem_biUnion]; exact Or.inl (Or.inl ⟨l', Finset.mem_univ _, ha⟩))]
      exact coeff_mem_adjoin_constants_of_coeff_mem (m.p l').τ (m.p l').id0 (hLk l') _
    refine ⟨cc, hcc, ?_, hcceq⟩
    letI := hσ l
    exact coeff_changeOfParameters_mem_of_mem i T hv A.boundaryIdeal (y l) (x l) (ε l) (τ₀ l) (m.p l) (m.p l') (e l) (hLS l) (hBl l) cc
      (fun a => (hcc.1 a).2.1) hcceq _ (closure_union_image_mono L₀ (by intro a ha; exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))) (hCT T (Finset.mem_singleton_self T)))
      (fun a => closure_union_image_mono L₀ (by intro b hb; exact Finset.mem_union.mpr (Or.inr hb)) (hCH _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
        Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩))) hkeep'
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
