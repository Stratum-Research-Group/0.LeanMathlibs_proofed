import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PhiPrincipalCharts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsInImageSubalgebra
import Desingularization.SemistableReduction.SncBlowups.ResidueImageIntegrality
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def ResidueImageNormalOfPhiEqTop (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g), VerticalSetting X.A X.L X.𝔰 X.G X.Y X.ξ X.φ → IsResidueMap X.L X.ξ X.ρ → ∀ R ∈ X.Y, R ≤ X.ξ → (1 : X.L.FormField) ∈ X.φ R → Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (imageSubalgebra X.ρ R)

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_pow_mem_span_of_isUnitIn (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (h : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R φ → ∃ b ∈ S, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) :
    ∃ n : ℕ, φ ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S := by
  have hsp := (hB.away_chart hO hφ hφ0).2
  have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away O φ) S := by
    rw [hB.span_local]
    intro R hR
    rw [hsp] at hR
    obtain ⟨b, hbS, hb⟩ := h R hR.1 hR.2
    have e : (1 : K) = b⁻¹ * b := by rw [inv_mul_cancel₀ hb.2.1]
    rw [e]
    exact (Submodule.span R S).smul_mem (⟨b⁻¹, hb.2.2⟩ : R) (Submodule.subset_span hbS)
  obtain ⟨n, hn⟩ := (hB.span_away hφ hφ0).1 h1
  exact ⟨n, by simpa using hn⟩

theorem le_of_forall_not_isUnitIn (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {O R ξ : Subalgebra vk.integer K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O) (hOξ : O ≤ ξ)
    (h : ∀ i ∈ O, ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ i → ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R i) : R ≤ ξ := by
  obtain ⟨p, _, hp, hRe, _⟩ := hB.atPrime (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR) hR
  rw [hRe]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hOξ hx) ?_)
  rintro x ⟨b, hb, rfl⟩
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b := by by_contra hc; exact hb ((hp b).2 hc)
  by_contra hc
  exact h b b.2 (fun hU' => hc hU'.2.2) hU
end

variable {X : DilatationContext g}

theorem imageSubalgebra_fg_of_le (hρ : IsResidueMap X.L X.ξ X.ρ) {O : Subalgebra X.L.valuation.integer X.L.FormField} (hOξ : O ≤ X.ξ) (hO : O.FG) : (imageSubalgebra X.ρ O).FG := by
  classical
  obtain ⟨s, hs⟩ := hO
  have hsξ : ∀ x ∈ s, x ∈ X.ξ := fun x hx => hOξ (hs ▸ Algebra.subset_adjoin hx)
  refine ⟨s.attach.image (fun x => X.ρ ⟨x.1, hsξ x.1 x.2⟩), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro z hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact VerticalResolutionHypotheses.mem_imageSubalgebra _ (hs ▸ Algebra.subset_adjoin x.2)
  · have key : ∀ y ∈ Algebra.adjoin X.L.valuation.integer (s : Set X.L.FormField), ∀ h : y ∈ X.ξ,
        X.ρ ⟨y, h⟩ ∈ Algebra.adjoin kk ((s.attach.image (fun x => X.ρ ⟨x.1, hsξ x.1 x.2⟩) : Finset X.K') : Set X.K') := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx =>
        intro h
        exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
      | algebraMap c =>
        intro h
        have e : (⟨algebraMap X.L.valuation.integer X.L.FormField c, h⟩ : X.ξ) = algebraMap X.L.valuation.integer X.ξ c := rfl
        rw [e, hρ.compat]
        exact Subalgebra.algebraMap_mem _ _
      | add x y hx hy ihx ihy =>
        intro h
        have hx' : x ∈ X.ξ := hOξ (hs ▸ hx)
        have hy' : y ∈ X.ξ := hOξ (hs ▸ hy)
        have e : (⟨x + y, h⟩ : X.ξ) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [e, RingHom.map_add]
        exact Subalgebra.add_mem _ (ihx hx') (ihy hy')
      | mul x y hx hy ihx ihy =>
        intro h
        have hx' : x ∈ X.ξ := hOξ (hs ▸ hx)
        have hy' : y ∈ X.ξ := hOξ (hs ▸ hy)
        have e : (⟨x * y, h⟩ : X.ξ) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
        rw [e, map_mul]
        exact Subalgebra.mul_mem _ (ihx hx') (ihy hy')
    show imageSubalgebra X.ρ O ≤ _
    unfold imageSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro z ⟨f, hf, rfl⟩
    exact key f (hs ▸ hf) f.2

theorem imageSubalgebra_spansFractionField_of_isLocalizationOf (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties X.L.valuation) (hρ : IsResidueMap X.L X.ξ X.ρ) {O : Subalgebra X.L.valuation.integer X.L.FormField}
    (hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O X.ξ) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (imageSubalgebra X.ρ O) := by
  intro x
  obtain ⟨w, rfl⟩ := hρ.surj x
  obtain ⟨a, haO, b, hbO, hbU, hw⟩ := hloc.2 w w.2
  refine ⟨X.ρ ⟨a, hloc.1 haO⟩, VerticalResolutionHypotheses.mem_imageSubalgebra _ haO, X.ρ ⟨b, hloc.1 hbO⟩, VerticalResolutionHypotheses.mem_imageSubalgebra _ hbO, ?_, ?_⟩
  · exact (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).2 hbU
  · have hb0 : X.ρ ⟨b, hloc.1 hbO⟩ ≠ 0 := (VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).2 hbU
    rw [eq_div_iff hb0, ← map_mul]
    congr 1
    apply Subtype.ext
    show (w : X.L.FormField) * b = a
    rw [hw, div_mul_cancel₀ _ hbU.2.1]

set_option maxHeartbeats 850000 in
theorem residueCondition_of_residueImageNormal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hRC : ResidueChartSpec g) (hResidueImageNormal : ResidueImageNormalOfPhiEqTop g) : ConductorExponentExists g := by
  intro X D hD hX O f hP
  have hB' := hB X.L.toDiscreteSubfieldOver
  have hρ := hX.res
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  obtain ⟨-, h2⟩ := hRC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ hX.set hX.res
  obtain ⟨hloc, -, -⟩ := h2 O hP.ch hP.sub hP.le
  have hfξ : f ∈ X.ξ := hP.le hP.mem
  set fb : X.K' := X.ρ ⟨f, hfξ⟩ with hfb
  have hfbO : fb ∈ imageSubalgebra X.ρ O := VerticalResolutionHypotheses.mem_imageSubalgebra _ hP.mem
  obtain ⟨-, T, hTf, hT⟩ := ChartAxioms.normalizationFinite kk (imageSubalgebra_fg_of_le hρ hP.le hP.ch.1) (imageSubalgebra_spansFractionField_of_isLocalizationOf hB' hρ hloc)
  have hξO : X.ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O := hB'.spec_iff.2 ⟨(hB'.spec_iff.1 (hX.set.op.2 X.ξ hX.set.memY).choose_spec.2.1).1, hloc⟩
  have hfU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ f := by
    have h1 := hX.set.unit
    rw [hP.gen X.ξ hξO] at h1
    exact VerticalResolutionHypotheses.isUnitIn_of_one_mem_span hfξ h1
  have key : ∀ τ ∈ T, ∃ n : ℕ, fb ^ n * τ ∈ imageSubalgebra X.ρ O := by
    intro τ hτ
    have hτN : τ ∈ Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O) := by
      rw [← SetLike.mem_coe, hT]; exact Submodule.subset_span hτ
    have hint := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.isIntegral_of_mem_normalization aB hτN
    obtain ⟨n, hn⟩ := exists_pow_mem_span_of_isUnitIn hB' hP.ch hP.mem hfU.2.1
      (S := {a | ∃ h : a ∈ X.ξ, a ∈ O ∧ X.ρ ⟨a, h⟩ * τ ∈ imageSubalgebra X.ρ O}) (by
      intro R hR hRf
      by_cases hc : ∃ i ∈ O, ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ i ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R i
      · obtain ⟨i, hiO, hiξ, hiR⟩ := hc
        refine ⟨i, ⟨hP.le hiO, hiO, ?_⟩, hiR⟩
        have h0 : X.ρ ⟨i, hP.le hiO⟩ = 0 := by
          by_contra h0; exact hiξ ((VerticalResolutionHypotheses.ne_zero_iff_isUnitIn hρ _).1 h0)
        rw [h0, zero_mul]; exact Subalgebra.zero_mem _
      · push_neg at hc
        have hRξ := le_of_forall_not_isUnitIn hB' hR hP.le (fun i hi h1 h2 => hc i hi h1 h2)
        have h1R : (1 : X.L.FormField) ∈ X.φ R := by
          rw [hP.gen R hR]
          have e : (1 : X.L.FormField) = (⟨f⁻¹, hRf.2.2⟩ : R) • f := by
            show (1 : X.L.FormField) = f⁻¹ * f; rw [inv_mul_cancel₀ hRf.2.1]
          rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hτR : τ ∈ imageSubalgebra X.ρ R :=
          hResidueImageNormal X hX.set hρ R (hP.sub hR) hRξ h1R τ (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.isIntegral_of_le aB (VerticalResolutionHypotheses.imageSubalgebra_mono (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR)) hint)
        obtain ⟨w, hwR, hwτ⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hτR
        obtain ⟨a, haO, b, hbO, hbU, hwab⟩ := (hB'.spec_iff.1 hR).2.2 w hwR
        refine ⟨b, ⟨hP.le hbO, hbO, ?_⟩, hbU⟩
        have e : X.ρ ⟨b, hP.le hbO⟩ * τ = X.ρ ⟨a, hP.le haO⟩ := by
          rw [← hwτ, ← map_mul]
          congr 1
          apply Subtype.ext
          show b * (w : X.L.FormField) = a
          rw [hwab, mul_div_cancel₀ _ hbU.2.1]
        rw [e]; exact VerticalResolutionHypotheses.mem_imageSubalgebra _ haO)
    have hspan : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {a | ∃ h : a ∈ X.ξ, a ∈ O ∧ X.ρ ⟨a, h⟩ * τ ∈ imageSubalgebra X.ρ O},
        ∃ h : x ∈ X.ξ, X.ρ ⟨x, h⟩ * τ ∈ imageSubalgebra X.ρ O := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨h, _, h2⟩ := hx; exact ⟨h, h2⟩
      | zero => exact ⟨X.ξ.zero_mem, by
          have : X.ρ ⟨0, X.ξ.zero_mem⟩ = 0 := map_zero X.ρ
          rw [this, zero_mul]; exact Subalgebra.zero_mem _⟩
      | add x y _ _ a b =>
        obtain ⟨hx, ax⟩ := a
        obtain ⟨hy, ay⟩ := b
        refine ⟨X.ξ.add_mem hx hy, ?_⟩
        have : X.ρ ⟨x + y, X.ξ.add_mem hx hy⟩ = X.ρ ⟨x, hx⟩ + X.ρ ⟨y, hy⟩ := by rw [← RingHom.map_add]; rfl
        rw [this, add_mul]; exact Subalgebra.add_mem _ ax ay
      | smul r x _ hx =>
        obtain ⟨h, a⟩ := hx
        rw [Subalgebra.smul_def, smul_eq_mul]
        have hr : (r : X.L.FormField) ∈ X.ξ := hP.le r.2
        refine ⟨X.ξ.mul_mem hr h, ?_⟩
        have : X.ρ ⟨r * x, X.ξ.mul_mem hr h⟩ = X.ρ ⟨r, hr⟩ * X.ρ ⟨x, h⟩ := by rw [← map_mul]; rfl
        rw [this, mul_assoc]
        exact Subalgebra.mul_mem _ (VerticalResolutionHypotheses.mem_imageSubalgebra _ r.2) a
    obtain ⟨h, hρn⟩ := hspan _ hn
    refine ⟨n, ?_⟩
    have : X.ρ ⟨f ^ n, h⟩ = fb ^ n := by rw [hfb, ← map_pow]; rfl
    rwa [this] at hρn
  choose! nf hnf using key
  refine ⟨hTf.toFinset.sup nf, fun fb' hfb' z hz => ?_⟩
  obtain ⟨hf', hfe⟩ := hfb'
  have : fb' = fb := by rw [← hfe]
  subst this
  change z ∈ Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O) at hz
  rw [← SetLike.mem_coe, hT] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have hle : nf x ≤ hTf.toFinset.sup nf := Finset.le_sup (hTf.mem_toFinset.2 hx)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hfbO _) (hnf x hx)
  | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ a b => rw [mul_add]; exact Subalgebra.add_mem _ a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact Subalgebra.mul_mem _ r.2 hx

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
