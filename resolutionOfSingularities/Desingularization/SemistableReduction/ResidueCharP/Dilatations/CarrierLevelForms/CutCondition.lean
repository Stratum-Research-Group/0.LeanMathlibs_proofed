import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PhiEqTopConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupPointOnResidueChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsInImageSubalgebra
import Desingularization.SemistableReduction.SncBlowups.PreimageIdealCoherence
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem span_subset {A : Type*} [CommRing A] {F : Type*} [Field F] [Algebra A F] (R : Subalgebra A F) {S : Set F} (hS : S ⊆ R) :
    ((Submodule.span R S : Submodule R F) : Set F) ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem span_pow_subset {A : Type*} [CommRing A] {F : Type*} [Field F] [Algebra A F] (R : Subalgebra A F) {S : Set F} (hS : S ⊆ R) (n : ℕ) :
    (((Submodule.span R S) ^ n : Submodule R F) : Set F) ⊆ R := by
  have h1 : Submodule.span R S ≤ 1 := Submodule.span_le.2 fun t ht => Submodule.mem_one.2 ⟨⟨t, hS ht⟩, rfl⟩
  have hp : ∀ n : ℕ, (Submodule.span R S) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (ih ha) (h1 hb)).trans (by rw [mul_one])
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (hp n hx)
  exact y.2

theorem span_pow_subset_nonunits [Desingularization.PerfectBaseField kk] {K' : Type u} [Field K'] [Algebra kk K'] {R : Subalgebra kk K'} (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {S : Set K'}
    (hS : S ⊆ Desingularization.LogRegularModels.nonUnits R) {n : ℕ} (hn : 1 ≤ n) : (((Submodule.span R S) ^ n : Submodule R K') : Set K') ⊆ Desingularization.LogRegularModels.nonUnits R := by
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have hN : ((Submodule.span R (Desingularization.LogRegularModels.nonUnits R) : Submodule R K') : Set K') = Desingularization.LogRegularModels.nonUnits R := aB.nonU_add hl
  have hSN : Submodule.span R S ≤ Submodule.span R (Desingularization.LogRegularModels.nonUnits R) := Submodule.span_mono hS
  have hNN : Submodule.span R (Desingularization.LogRegularModels.nonUnits R) * Submodule.span R (Desingularization.LogRegularModels.nonUnits R) ≤ Submodule.span R (Desingularization.LogRegularModels.nonUnits R) := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    have haR : a ∈ R := by
      have : a ∈ Desingularization.LogRegularModels.nonUnits R := by rw [← hN]; exact ha
      exact this.1
    have : (⟨a, haR⟩ : R) • b ∈ Submodule.span R (Desingularization.LogRegularModels.nonUnits R) := Submodule.smul_mem _ _ hb
    rwa [Subalgebra.smul_def] at this
  have hp : ∀ m, 1 ≤ m → (Submodule.span R S) ^ m ≤ Submodule.span R (Desingularization.LogRegularModels.nonUnits R) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [pow_one]; exact hSN
    | succ m _ ih =>
      rw [pow_succ]
      exact (Submodule.mul_le.2 fun a ha b hb => Submodule.mul_mem_mul (ih ha) (hSN hb)).trans hNN
  intro x hx
  rw [← hN]
  exact hp n hn hx

variable {X : DilatationContext g}

theorem image_mem_spec_image_of_isLocalizationOf [Desingularization.PerfectBaseField kk] (hρ : IsResidueMap X.L X.ξ X.ρ) {O R : Subalgebra X.L.valuation.integer X.L.FormField} (hRξ : R ≤ X.ξ) (hRO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R)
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

set_option maxHeartbeats 1000000 in
theorem cutCondition_of_residueCharts [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hRC : ResidueChartSpec g) : PhiEqTopOfJZeroEqTop g := by
  intro X D hD hX s d hs R hR hRξ h1
  by_contra hφ
  have hDd : IsDiscreteBase X.L.valuation := isDiscreteBase_discreteSubfieldOver X.L.toDiscreteSubfieldOver
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties X.L.valuation := specLocalization_of_isDiscreteBase hDd
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have hρ := hX.res
  obtain ⟨O, hO, hRO, hOY⟩ := hX.set.op.2 R hR
  have hRl := hB.spec_iff.1 hRO
  have hOR : O ≤ R := hRl.2.1
  have hOξ : O ≤ X.ξ := hOR.trans hRξ
  obtain ⟨huq, h2⟩ := hRC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ hX.set hρ
  obtain ⟨-, hNc, hiff⟩ := h2 O hO hOY hOξ
  have hC := image_mem_spec_image_of_isLocalizationOf (X := X) hρ hRξ hRl.1 hRl.2
  obtain ⟨Sφ, -, hSφO, -, hSφe⟩ := hX.set.phiI O hO hOY
  have hφR : X.φ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R Sφ := hSφe R hRO
  have hφnon : ∀ f : X.ξ, (f : X.L.FormField) ∈ X.φ R → X.ρ f ∈ Desingularization.LogRegularModels.nonUnits (imageSubalgebra X.ρ R) := by
    intro f hf
    rw [hφR] at hf
    have hfR : (f : X.L.FormField) ∈ R := span_subset R (fun x hx => hOR (hSφO hx)) hf
    have hfn : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f : X.L.FormField) := by
      intro hu
      apply hφ
      rw [hφR]
      have := Submodule.smul_mem (Submodule.span R Sφ) (⟨(f : X.L.FormField)⁻¹, hu.2.2⟩ : R) hf
      show (1 : X.L.FormField) ∈ Submodule.span R Sφ
      have e : ((⟨(f : X.L.FormField)⁻¹, hu.2.2⟩ : R) • (f : X.L.FormField)) = 1 := by
        show (f : X.L.FormField)⁻¹ * (f : X.L.FormField) = 1
        exact inv_mul_cancel₀ hu.2.1
      rwa [e] at this
    refine ⟨VerticalResolutionHypotheses.mem_imageSubalgebra f hfR, fun hu => ?_⟩
    obtain ⟨w, hwR, hw⟩ := VerticalResolutionHypotheses.exists_mem_of_mem_imageSubalgebra hρ hu.2.2
    have h0 : X.ρ (1 - f * w) = 0 := by
      rw [RingHom.map_sub, map_one, map_mul, hw, mul_inv_cancel₀ hu.2.1, sub_self]
    have hker := (hρ.ker (1 - f * w)).1 h0
    have hfw : (f : X.L.FormField) * (w : X.L.FormField) ∈ R := R.mul_mem hfR hwR
    rcases hRl.1 _ hfw with h | h
    · apply hfn
      refine ⟨hfR, fun h0' => h.2.1 (by rw [h0', zero_mul]), ?_⟩
      have : (f : X.L.FormField)⁻¹ = (w : X.L.FormField) * ((f : X.L.FormField) * (w : X.L.FormField))⁻¹ := by
        have hw0 : (w : X.L.FormField) ≠ 0 := fun h0' => h.2.1 (by rw [h0', mul_zero])
        have hf0 : (f : X.L.FormField) ≠ 0 := fun h0' => h.2.1 (by rw [h0', zero_mul])
        field_simp
      rw [this]; exact R.mul_mem hwR h.2.2
    · apply hker.2
      have e : ((1 - f * w : X.ξ) : X.L.FormField) = 1 - (f : X.L.FormField) * (w : X.L.FormField) := by push_cast; ring
      rw [e]
      exact ⟨hRξ h.1, h.2.1, hRξ h.2.2⟩
  have main : ∀ Q : Ideal (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)), Q.IsPrime →
      Desingularization.LogRegularModels.Dominates (Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) Q) (imageSubalgebra X.ρ R) → False := by
    intro Q hQ hd
    have hR'N : Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) Q ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) := ⟨Q, hQ, rfl⟩
    set R' := Desingularization.LogRegularModels.localizationAt (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) Q with hR'def
    have hR'X : R' ∈ normalizedResidueSpace X.Y X.ρ := ((hiff R').1 hR'N).1
    have hR'F : R' ∈ X.F'.X := by rw [hX.resV.X_eq]; exact hR'X
    have hb : LiesOverLevelPoint X.Y X.ρ R' R := ⟨hR, hRξ, hd⟩
    have hR'l := aB.spec_iff.1 hR'N
    have hNR' : Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O) ≤ R' := hR'l.2.1
    have hnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R' := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec hNc.2.2 hR'N
    have hNu : ((Submodule.span R' (Desingularization.LogRegularModels.nonUnits R') : Submodule R' X.K') : Set X.K') = Desingularization.LogRegularModels.nonUnits R' := aB.nonU_add hR'l.1
    have hπ : X.F'.π R' ⊆ Desingularization.LogRegularModels.nonUnits R' := by
      rw [hX.resV.π_eq R' hR'F, VerticalResolutionHypotheses.residueIdeal_eq_spanIn_imageSet (fun R₂ h => huq R' R₂ R hR'l.1 h hb) hb, ← hNu]
      refine Submodule.span_mono ?_
      rintro z ⟨f, hf, rfl⟩
      exact hd.2 (hφnon f hf)
    have hNF : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)) ⊆ X.F'.X := by
      rw [hX.resV.X_eq]; exact fun R₁ h => ((hiff R₁).1 h).1
    obtain ⟨Sa, -, hSaN, -, hSae⟩ := hX.st.1.1 _ hNc hNF
    have haR' : X.a R' ⊆ R' := by
      rw [hSae R' hR'N]; exact span_subset R' (fun x hx => hNR' (hSaN hx))
    have hiclR' : Desingularization.LogRegularModels.integralClosureIdeal R' (X.a R') ⊆ R' := fun x hx => (Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties.integralClosure_subset_radical_of_isNormal aB hnorm haR' hx).1
    have hP1 := span_pow_subset_nonunits hR'l.1 hπ hs
    have hP2 := span_pow_subset R' hiclR' d
    have hI : Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal X.F'.π s) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) d) R' ⊆ Desingularization.LogRegularModels.nonUnits R' := by
      show ((Submodule.span R' _ : Submodule R' X.K') : Set X.K') ⊆ _
      rw [← hNu]
      refine Submodule.span_mono ?_
      rintro f ⟨x, hx, y, hy, rfl⟩
      have hxN := hP1 hx
      have hyR : y ∈ R' := hP2 hy
      refine ⟨R'.mul_mem hxN.1 hyR, fun hu => hxN.2 ?_⟩
      have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
      have hy0 : y ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
      refine ⟨hxN.1, hx0, ?_⟩
      have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
      rw [this]; exact R'.mul_mem hyR hu.2.2
    have h1' : (1 : X.L.FormField) ∈ R ∧ ∀ h : (1 : X.L.FormField) ∈ X.ξ, ∀ R₁ ∈ normalizedResidueSpace X.Y X.ρ, LiesOverLevelPoint X.Y X.ρ R₁ R →
        X.ρ ⟨1, h⟩ ∈ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal X.F'.π s) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) d)) R₁ := h1
    have hone := h1'.2 X.ξ.one_mem R' hR'X hb
    have e1 : X.ρ ⟨1, X.ξ.one_mem⟩ = 1 := map_one X.ρ
    rw [e1] at hone
    obtain ⟨-, n, hn⟩ := Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties.integralClosure_subset_radical_of_isNormal aB hnorm (fun x hx => (hI hx).1) hone
    rw [one_pow] at hn
    have : (1 : X.K') ∈ Desingularization.LogRegularModels.nonUnits R' := by
      have h2 : Desingularization.LogRegularModels.spanIn R' (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal X.F'.π s) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) d) R') ⊆ Desingularization.LogRegularModels.nonUnits R' := by
        show ((Submodule.span R' _ : Submodule R' X.K') : Set X.K') ⊆ _
        rw [← hNu]; exact Submodule.span_mono hI
      exact h2 hn
    exact this.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  obtain ⟨m, hmu, hm⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.exists_isUnitIn_inclusion_mem_of_forall_prime aB (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.le_normalization aB (imageSubalgebra X.ρ O))
    (fun n hn => (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_normalization aB).1 hn) hC ⊥ (fun Q hQ hd _ => main Q hQ hd)
  have hm0 := (Submodule.mem_bot _).1 hm
  exact hmu.2.1 (congrArg Subtype.val hm0)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
