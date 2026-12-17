import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ReducedPresentation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries Desingularization.SemistableReduction.LevelIdeals.WeightGrading Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
  {ρ : ξ →+* K'}

theorem exists_eq_residue_of_mem_residueImage (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ≤ ξ) {z : K'} (hz : z ∈ imageSubalgebra ρ R) :
    ∃ f : ξ, (f : L.FormField) ∈ R ∧ ρ f = z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap a =>
    obtain ⟨c, rfl⟩ := residueMap_comp_levelIntegerToInteger_surjective L.toDiscreteSubfieldOver a
    exact ⟨algebraMap L.valuation.integer ξ c, R.algebraMap_mem c, hρ.compat c⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨f', hf', rfl⟩ := hy
    exact ⟨f + f', R.add_mem hf hf', RingHom.map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨f', hf', rfl⟩ := hy
    exact ⟨f * f', R.mul_mem hf hf', map_mul _ _ _⟩

theorem fg_residueImage_of_fg (hρ : IsResidueMap L ξ ρ) {O : Subalgebra L.valuation.integer L.FormField} (hO : O.FG) (hOξ : O ≤ ξ) : (imageSubalgebra ρ O).FG := by
  classical
  obtain ⟨T, hT⟩ := hO
  have hTξ : ∀ t ∈ T, t ∈ ξ := fun t ht => hOξ (hT ▸ Algebra.subset_adjoin ht)
  refine ⟨T.attach.image fun t => ρ ⟨t.1, hTξ t.1 t.2⟩, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le fun z hz => ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and] at hz
    obtain ⟨t, rfl⟩ := hz
    exact mem_imageSubalgebra _ (hT ▸ Algebra.subset_adjoin t.2)
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hOξ hz
    have key : ∀ x (hx : x ∈ Algebra.adjoin L.valuation.integer (T : Set L.FormField)), ∀ h : x ∈ ξ,
        ρ ⟨x, h⟩ ∈ Algebra.adjoin kk ((T.attach.image fun t => ρ ⟨t.1, hTξ t.1 t.2⟩ : Finset K') : Set K') := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        intro h
        exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
      | algebraMap c =>
        intro h
        have : (⟨algebraMap L.valuation.integer L.FormField c, h⟩ : ξ) = algebraMap L.valuation.integer ξ c := rfl
        rw [this, hρ.compat c]
        exact Subalgebra.algebraMap_mem _ _
      | add x y hx' hy' hx hy =>
        intro h
        have e : (⟨x + y, h⟩ : ξ) = ⟨x, hOξ (hT ▸ hx')⟩ + ⟨y, hOξ (hT ▸ hy')⟩ := rfl
        rw [e, RingHom.map_add]
        exact add_mem (hx _) (hy _)
      | mul x y hx' hy' hx hy =>
        intro h
        have e : (⟨x * y, h⟩ : ξ) = ⟨x, hOξ (hT ▸ hx')⟩ * ⟨y, hOξ (hT ▸ hy')⟩ := rfl
        rw [e, map_mul]
        exact mul_mem (hx _) (hy _)
    exact key f (hT ▸ hf) f.2

theorem isFrac_residueImage_of_isLocalization (hρ : IsResidueMap L ξ ρ) {O : Subalgebra L.valuation.integer L.FormField} (hO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O ξ) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (imageSubalgebra ρ O) := by
  intro z
  obtain ⟨f, rfl⟩ := hρ.surj z
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hO.2 f f.2
  have hb0 : ρ ⟨b, hO.1 hb⟩ ≠ 0 := fun h0 => ((hρ.ker _).1 h0).2 hbu
  refine ⟨ρ ⟨a, hO.1 ha⟩, mem_imageSubalgebra _ ha, ρ ⟨b, hO.1 hb⟩, mem_imageSubalgebra _ hb, hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  show (f : L.FormField) * b = a
  rw [he, div_mul_cancel₀ _ hbu.2.1]
end

section
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
  {ρ : ξ →+* K'} {tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'}

theorem numVars_eq_gradingDim_of_induces (hind : InducesReducedPresentation ρ A.c.tor tor') : tor'.N = A.j := by
  obtain ⟨hN, -⟩ := hind
  obtain ⟨-, -, hj, -⟩ := A.c.isTor
  exact hN.symm.trans hj

theorem residue_mem_weightSubmodule_of_mem_piece (hind : InducesReducedPresentation ρ A.c.tor tor') (l : Fin A.j → ℤ) (f : ξ) (hf : L.incl (f : L.FormField) ∈ A.F.G.pc l) :
    ρ f ∈ weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l := by
  obtain ⟨-, -, hj, hrel⟩ := A.c.isTor
  exact mem_weightSubmodule_of_isInducedPresentation (subalgebraToField_injective L ξ) ((induces_iff_induces_comp_inclusion ρ _ _).1 hind) hj l f (hrel l _ hf) _

theorem residue_mem_iSup_weightSubmodule_inf_residueImage (hind : InducesReducedPresentation ρ A.c.tor tor') {O : Subalgebra L.valuation.integer L.FormField} (hO : IsGraded A L O) (hOξ : O ≤ ξ) (f : ξ)
    (hf : (f : L.FormField) ∈ O) : ρ f ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l ⊓ Subalgebra.toSubmodule (imageSubalgebra ρ O) := by
  classical
  obtain ⟨s, c, hc, he⟩ := hO f hf
  let c' : (Fin A.j → ℤ) → ξ := fun l => if h : l ∈ s then ⟨c l, hOξ (hc l h).1⟩ else 0
  have hc'O : ∀ l, ((c' l : ξ) : L.FormField) ∈ O := by
    intro l; by_cases h : l ∈ s
    · simp only [c', dif_pos h]; exact (hc l h).1
    · simp only [c', dif_neg h]; exact O.zero_mem
  have hc'G : ∀ l, L.incl ((c' l : ξ) : L.FormField) ∈ A.F.G.pc l := by
    intro l; by_cases h : l ∈ s
    · simp only [c', dif_pos h]; exact (hc l h).2
    · simp only [c', dif_neg h, ZeroMemClass.coe_zero, map_zero]; exact (A.F.G.pc l).zero_mem
  have hf' : f = ∑ l ∈ s, c' l := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, he]
    exact Finset.sum_congr rfl fun l hl => by simp only [c', dif_pos hl]
  rw [hf', RingHom.map_finsetSum]
  exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l ⟨residue_mem_weightSubmodule_of_mem_piece hind l _ (hc'G l), mem_imageSubalgebra _ (hc'O l)⟩

theorem exists_eq_div_of_mem_iSup_weightSubmodule (hρ : IsResidueMap L ξ ρ) (hind : InducesReducedPresentation ρ A.c.tor tor') (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {O : Subalgebra L.valuation.integer L.FormField}
    (hO : IsGraded A L O) (hξO : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O) (x : K') :
    ∃ a ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l, ∃ b ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l, b ≠ 0 ∧ x = a / b := by
  obtain ⟨-, hlo⟩ := hBL.spec_iff.1 hξO
  obtain ⟨f, rfl⟩ := hρ.surj x
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hlo.2 f f.2
  have mono : ∀ y, y ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l ⊓ Subalgebra.toSubmodule (imageSubalgebra ρ O) →
      y ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l :=
    fun y hy => SetLike.le_def.1 (iSup_mono fun l => inf_le_left) hy
  have hb0 : ρ ⟨b, hlo.1 hb⟩ ≠ 0 := fun h0 => ((hρ.ker _).1 h0).2 hbu
  refine ⟨ρ ⟨a, hlo.1 ha⟩, mono _ (residue_mem_iSup_weightSubmodule_inf_residueImage hind hO hlo.1 _ ha), ρ ⟨b, hlo.1 hb⟩, mono _ (residue_mem_iSup_weightSubmodule_inf_residueImage hind hO hlo.1 _ hb), hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  show (f : L.FormField) * b = a
  rw [he, div_mul_cancel₀ _ hbu.2.1]

theorem finCast_surjective {n m : ℕ} (h : n = m) : Function.Surjective (Fin.cast h) := fun a => ⟨Fin.cast h.symm a, by simp⟩

noncomputable def imageGrading (hind : InducesReducedPresentation ρ A.c.tor tor')
    (hfr : ∀ x : K', ∃ a ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l, ∃ b ∈ ⨆ l, weightSubmodule tor'.τ (Fin.cast (numVars_eq_gradingDim_of_induces hind)) l, b ≠ 0 ∧ x = a / b) :
    Desingularization.LogRegularModels.TorusGrading kk K' A.j :=
  eigenGrading (τ := tor'.τ) (finCast_surjective (numVars_eq_gradingDim_of_induces hind)) hfr

theorem isTorusPresentation_of_induces (hind : InducesReducedPresentation ρ A.c.tor tor') (hfr) : Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation (imageGrading hind hfr) tor' := by
  obtain ⟨hT, hε, -, -⟩ := A.c.isTor
  obtain ⟨hN, hε', ⟨t, ht, ht'⟩, -⟩ := id hind
  refine ⟨?_, fun i => ?_, numVars_eq_gradingDim_of_induces hind, fun l f hf => eq_mul_of_mem_weightSubmodule tor'.τ _ l f hf⟩
  · have : t = 1 := subalgebraToField_injective L ξ (by rw [map_one]; exact ht.trans hT)
    rw [ht', this, map_one]
  · have := hε' (Fin.cast hN.symm i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [this, hε]
end

end Desingularization.SemistableReduction.LevelIdeals
