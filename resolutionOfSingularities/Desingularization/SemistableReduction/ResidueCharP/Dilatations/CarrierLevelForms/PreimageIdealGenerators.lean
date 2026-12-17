import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ExceptionalIdealCover
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupPointOnResidueChart
import Desingularization.SemistableReduction.SncBlowups.PreimageIdealCoherence
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
open Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {a y : K} (ha : a ∈ R) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) :
    a * y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S :=
  (Submodule.span R S).smul_mem (⟨a, ha⟩ : R) hy

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => show (r : K) * x ∈ R; exact R.mul_mem r.2 hx

theorem exists_isUnitIn_not_isUnitIn_of_not_le {O R ξ : Subalgebra vk.integer K} (hOξ : O ≤ ξ) (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R) (hR : ¬ R ≤ ξ) :
    ∃ b ∈ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b ∧ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ b := by
  by_contra H
  push_neg at H
  apply hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
  have hbξ := H b hb hbu
  rw [div_eq_mul_inv]
  exact ξ.mul_mem (hOξ ha) hbξ.2.2
end

variable {X : DilatationContext g}

theorem preimageIdeal_eq_of_not_le {J' : Desingularization.LogRegularModels.IdealSheaf kk X.K'} {R : Subalgebra X.L.valuation.integer X.L.FormField} (hR : ¬ R ≤ X.ξ) :
    preimageIdeal X.Y X.ρ J' R = (R : Set X.L.FormField) := by
  ext f
  constructor
  · exact fun hf => hf.1
  · exact fun hf => ⟨hf, fun _ _ _ hb => absurd hb.2.1 hR⟩

theorem imageSubalgebra_mem_spec [Desingularization.PerfectBaseField kk] (hρ : IsResidueMap X.L X.ξ X.ρ) {O R : Subalgebra X.L.valuation.integer X.L.FormField} (hRξ : R ≤ X.ξ) (hRO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R)
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R) : imageSubalgebra X.ρ R ∈ Desingularization.LogRegularModels.spec (imageSubalgebra X.ρ O) := by
  refine (ChartAxioms.subalgebraSpectrumProperties kk).spec_iff.2 ⟨?_, VerticalResolutionHypotheses.imageSubalgebra_mono hl.1, fun x hx => ?_⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hx
    rcases hRO (w : X.L.FormField) hw with h | h
    · left; exact VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hRξ h
    · right
      have h1 := VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hRξ h
      have e : X.ρ ⟨1 - (w : X.L.FormField), hRξ h.1⟩ = 1 - X.ρ w := by rw [← map_one X.ρ, ← RingHom.map_sub]; rfl
      rw [e] at h1; exact h1
  · obtain ⟨w, hw, rfl⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hx
    obtain ⟨a, haO, b, hbO, hbU, hw'⟩ := hl.2 w hw
    have hbu := VerticalResolutionHypotheses.isUnitIn_imageSubalgebra_of_isUnitIn (ρ := X.ρ) hRξ hbU
    refine ⟨X.ρ ⟨a, hRξ (hl.1 haO)⟩, VerticalResolutionHypotheses.mem_imageSubalgebra _ haO, X.ρ ⟨b, hRξ hbU.1⟩, VerticalResolutionHypotheses.mem_imageSubalgebra _ hbO, hbu, ?_⟩
    rw [eq_div_iff hbu.2.1]
    have ew : X.ρ w = X.ρ ⟨(w : X.L.FormField), w.2⟩ := rfl
    rw [ew, ← residueMap_mk_mul X.ρ w.2 (hRξ hbU.1)]
    exact residueMap_congr X.ρ _ _ (by rw [hw', div_mul_cancel₀ _ hbU.2.1])

theorem exists_residueMap_eq_mul_of_isUnitIn (hρ : IsResidueMap X.L X.ξ X.ρ) {O R : Subalgebra X.L.valuation.integer X.L.FormField} (hRξ : R ≤ X.ξ) (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R) {m : X.K'}
    (hmu : Desingularization.LogRegularModels.IsUnitIn (imageSubalgebra X.ρ R) m) : ∃ t c : X.ξ, (t : X.L.FormField) ∈ O ∧ (c : X.L.FormField) ∈ O ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (t : X.L.FormField) ∧ X.ρ t = m * X.ρ c := by
  obtain ⟨r, hr, hre⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hmu.2.2
  obtain ⟨c, hc, t, ht, htu, hrct⟩ := hl.2 r hr
  let t' : X.ξ := ⟨t, hRξ (hl.1 ht)⟩
  let c' : X.ξ := ⟨c, hRξ (hl.1 hc)⟩
  have e : r * t' = c' := Subtype.ext (by
    show (r : X.L.FormField) * t = c
    rw [hrct]; field_simp [htu.2.1])
  have e2 : X.ρ r * X.ρ t' = X.ρ c' := by rw [← map_mul, e]
  rw [hre] at e2
  refine ⟨t', c', ht, hc, htu, ?_⟩
  rw [← e2, ← mul_assoc, mul_inv_cancel₀ hmu.2.1, one_mul]

theorem preimageIdeal_eq_span_of_not_le (hρ : IsResidueMap X.L X.ξ X.ρ) {J' : Desingularization.LogRegularModels.IdealSheaf kk X.K'} {O R : Subalgebra X.L.valuation.integer X.L.FormField} (hOξ : O ≤ X.ξ)
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R) (hRξ : ¬ R ≤ X.ξ) {Z : Set X.K'} (h0 : (0 : X.K') ∈ Z) :
    preimageIdeal X.Y X.ρ J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Z} := by
  rw [preimageIdeal_eq_of_not_le hRξ]
  ext x
  constructor
  · intro hx
    obtain ⟨b, hbO, hbu, hbξ⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hOξ hl hRξ
    have hbS : b ∈ {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Z} := by
      refine ⟨hbO, fun h => ?_⟩
      have : X.ρ ⟨b, h⟩ = 0 := by
        by_contra h0; exact hbξ ((VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).1 h0)
      rw [this]
      exact h0
    have := mul_mem_span (R.mul_mem hx hbu.2.2) (Submodule.subset_span hbS)
    rwa [mul_assoc, inv_mul_cancel₀ hbu.2.1, mul_one] at this
  · exact fun hx => span_subset_of_subset (by intro f hf; exact hl.1 hf.1) hx

theorem mem_preimageIdeal_of_mem_span {J' : Desingularization.LogRegularModels.IdealSheaf kk X.K'} {O R : Subalgebra X.L.valuation.integer X.L.FormField}
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R) (hRξ : R ≤ X.ξ) {Z : Set X.K'}
    (hZ : ∀ R' ∈ normalizedResidueSpace X.Y X.ρ, LiesOverLevelPoint X.Y X.ρ R' R → ∃ T : Set X.K', J' R' = Desingularization.LogRegularModels.spanIn R' T ∧ Z ⊆ Desingularization.LogRegularModels.spanIn R' T) {x : X.L.FormField}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Z}) : x ∈ preimageIdeal X.Y X.ρ J' R := by
  have hS0R : {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Z} ⊆ (R : Set X.L.FormField) := fun f hf => hl.1 hf.1
  refine ⟨span_subset_of_subset hS0R hx, fun h R' hR' hb => ?_⟩
  obtain ⟨T, hTe, hZT⟩ := hZ R' hR' hb
  rw [hTe]
  obtain ⟨h2', hz⟩ := VerticalResolutionHypotheses.map_mem_span_imageSet hRξ hb.2.2.1 hS0R hx
  have hsub : imageSet X.ρ {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Z} ⊆ Desingularization.LogRegularModels.spanIn R' T := by
    rintro z ⟨f, hf, rfl⟩
    exact hZT (hf.2 f.2)
  exact (Submodule.span_le.2 hsub) hz

theorem exists_isUnitIn_mul_mem_span_normalization [Desingularization.PerfectBaseField kk] {K' : Type u} [Field K'] [Algebra kk K'] {A C : Subalgebra kk K'} (hC : C ∈ Desingularization.LogRegularModels.spec A) (T : Set K') (y : K')
    (hy : ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A), Desingularization.LogRegularModels.Dominates R' C → y ∈ Desingularization.LogRegularModels.spanIn R' T) :
    ∃ m ∈ A, Desingularization.LogRegularModels.IsUnitIn C m ∧ m * y ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization A) T := by
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  obtain ⟨m, hmu, hmI⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.exists_isUnitIn_inclusion_mem_of_forall_prime aB (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.le_normalization aB A)
    (fun n hn => (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_normalization aB).1 hn) hC (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.colonIdeal _ T y) (by
      intro Q hQ hd hIQ
      have hR'N : Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization A) Q ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A) := ⟨Q, hQ, rfl⟩
      have h1 := hy _ hR'N hd
      obtain ⟨b, hbN, hbu, hbm⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spanIn_iff_exists_isUnitIn_mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hQ)).1 h1
      have hbI : (⟨b, hbN⟩ : Desingularization.LogRegularModels.normalization A) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.colonIdeal _ T y := hbm
      exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨b, hbN⟩).1 hbu (hIQ hbI))
  exact ⟨m, m.2, hmu, hmI⟩

theorem mem_span_of_mem_preimageIdeal [Desingularization.PerfectBaseField kk] (hρ : IsResidueMap X.L X.ξ X.ρ) {J' : Desingularization.LogRegularModels.IdealSheaf kk X.K'} {O R : Subalgebra X.L.valuation.integer X.L.FormField} (hOξ : O ≤ X.ξ)
    (hRY : R ∈ X.Y) (hRl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O R) (hRξ : R ≤ X.ξ) (T : Set X.K')
    (hNX : ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)), R' ∈ normalizedResidueSpace X.Y X.ρ ∧ J' R' = Desingularization.LogRegularModels.spanIn R' T) {x : X.L.FormField}
    (hx : x ∈ preimageIdeal X.Y X.ρ J' R) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) T} := by
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  obtain ⟨hxR, hx'⟩ := hx
  obtain ⟨a, haO, s, hsO, hsu, rfl⟩ := hl.2 _ hxR
  have haξ : a ∈ X.ξ := hOξ haO
  have hsξ : s ∈ X.ξ := hOξ hsO
  have hxξ : a / s ∈ X.ξ := hRξ hxR
  have haJ : ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)), Desingularization.LogRegularModels.Dominates R' (imageSubalgebra X.ρ R) → X.ρ ⟨a, haξ⟩ ∈ Desingularization.LogRegularModels.spanIn R' T := by
    intro R' hR'N hd
    have h1 := hx' hxξ R' (hNX R' hR'N).1 ⟨hRY, hRξ, hd⟩
    rw [(hNX R' hR'N).2] at h1
    have e : X.ρ ⟨a, haξ⟩ = X.ρ ⟨s, hsξ⟩ * X.ρ ⟨a / s, hxξ⟩ := by
      rw [← residueMap_mk_mul X.ρ hsξ hxξ]
      exact residueMap_congr X.ρ _ _ (by field_simp [hsu.2.1])
    rw [e]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mul_mem_spanIn (hd.1 (VerticalResolutionHypotheses.mem_imageSubalgebra ⟨s, hsξ⟩ (hl.1 hsO))) h1
  obtain ⟨m, -, hmu, hmI'⟩ := exists_isUnitIn_mul_mem_span_normalization (imageSubalgebra_mem_spec hρ hRξ hRl hl) T _ haJ
  obtain ⟨t, c, htO, hcO, htu, hte⟩ := exists_residueMap_eq_mul_of_isUnitIn hρ hRξ hl hmu
  have htS : (t : X.L.FormField) * a ∈ {f | f ∈ O ∧ ∀ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) T} := by
    refine ⟨O.mul_mem htO haO, fun h => ?_⟩
    have e : X.ρ ⟨(t : X.L.FormField) * a, h⟩ = X.ρ t * X.ρ ⟨a, haξ⟩ := residueMap_mk_mul X.ρ t.2 haξ
    have e2 : X.ρ t * X.ρ ⟨a, haξ⟩ = X.ρ c * (m * X.ρ ⟨a, haξ⟩) := by rw [hte]; ring
    rw [e, e2]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mul_mem_spanIn (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.le_normalization aB _ (VerticalResolutionHypotheses.mem_imageSubalgebra c hcO)) hmI'
  have hts : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R ((t : X.L.FormField) * s) := VerticalResolutionHypotheses.valuationRing_isUnitIn_mul htu hsu
  have := mul_mem_span hts.2.2 (Submodule.subset_span htS)
  have e : ((t : X.L.FormField) * s)⁻¹ * ((t : X.L.FormField) * a) = a / s := by
    field_simp [htu.2.1, hsu.2.1]
  rwa [e] at this

theorem preimageIdeal_generated_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hRC : ResidueChartSpec g) : PreimageIdealGeneratedBySections g := by
  intro X hS hρ O hO hOX hOξ J' hJ
  have hB' := hBL X.L.toDiscreteSubfieldOver
  have aI := ChartAxioms.idealSheafAxioms kk
  obtain ⟨-, h2⟩ := hRC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ hS hρ
  obtain ⟨-, hNc, hiff⟩ := h2 O hO hOX hOξ
  have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) ⊆ normalizedResidueSpace X.Y X.ρ := fun R' h => ((hiff R').1 h).1
  obtain ⟨T, -, hTN, -, hTe⟩ := hJ _ hNc hNX
  have hsec : Desingularization.SemistableReduction.BirationalAlgebra.sections (X.normalizationChart O) J' = Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) T := (aI.sec_gen ⟨hTN, hTe⟩).1
  rw [hsec]
  refine ⟨fun f hf => hf.1, fun R hRO => ?_⟩
  have hRl := hB'.spec_iff.1 hRO
  by_cases hRξ : R ≤ X.ξ
  · ext x
    constructor
    · exact mem_span_of_mem_preimageIdeal hρ hOξ (hOX hRO) hRl.1 hRl.2 hRξ T (fun R' h => ⟨hNX h, hTe R' h⟩)
    · refine mem_preimageIdeal_of_mem_span hRl.2 hRξ (fun R' hR' hb => ?_)
      have hR'N := (hiff R').2 ⟨hR', R, hRO, hb⟩
      exact ⟨T, hTe R' hR'N, Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_spanIn_of_le (Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.le_of_mem_spec hR'N) Submodule.subset_span⟩
  · exact preimageIdeal_eq_span_of_not_le hρ hOξ hRl.2 hRξ (Submodule.span _ T).zero_mem

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
