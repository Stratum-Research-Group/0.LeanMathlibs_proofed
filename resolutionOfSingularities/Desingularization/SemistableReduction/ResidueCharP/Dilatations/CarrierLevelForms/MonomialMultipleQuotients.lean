import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitMonomialQuotient
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MulInvIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResiduePointOverLogPoint
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

theorem isMonomialAt_closureIdeal (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) {A' S ξ : Subalgebra L.valuation.integer L.FormField}
    (hA' : IsLogChartWith L A' t e z) (hS : S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hξ : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') (hSξ : S ≤ ξ) (hstr : MaximalIdealMonomial L ξ) :
    IsMonomialAt L (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) S := by
  obtain ⟨hPA, -⟩ := hA'.2.2.1
  have hPS : logChartAlgebra L t e z ≤ S := hPA.trans (hB.spec_iff.1 hS).2.1
  have hPξ : logChartAlgebra L t e z ≤ ξ := hPS.trans hSξ
  have hξloc := (hB.spec_iff.1 hξ).1
  let 𝔞 : Set (L.E × (Fin r → ℤ)) := polytopeMonoidNonzero L.toDiscreteSubfieldOver t \ unitFace L t e ξ
  have h𝔞i : ∀ q ∈ 𝔞, ∀ q' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (q.1 * q'.1, q.2 + q'.2) ∈ 𝔞 := by
    rintro q ⟨hq, hqn⟩ q' hq'
    refine ⟨polytopeMonoidNonzero_mul_mem hq hq', fun hu => hqn ⟨hq, ?_⟩⟩
    have h2 := hu.2
    rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at h2
    refine ⟨hPξ (monomialTerm_mem_logChartAlgebra hq.1), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2, ?_⟩
    have : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q)⁻¹ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q' * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q')⁻¹ := by
      have h3 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2
      have h4 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq'.2
      field_simp
    rw [this]; exact ξ.mul_mem (hPξ (monomialTerm_mem_logChartAlgebra hq'.1)) h2.2.2
  have hN : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ = monomialIdeal L e 𝔞 ξ := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [hstr.2] at hx
      refine Submodule.span_le.2 ?_ hx
      rintro y ⟨hyN, hyM⟩
      obtain ⟨q, hq, hq0, hqU⟩ := hLM kk g g.E₀ K L A' r s m t e z hA' ξ hξ y hyM
      have hT := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
      have hq𝔞 : q ∈ 𝔞 := ⟨⟨hq, hq0⟩, fun hu => hyN.2 (by
        have : y = y / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := (div_mul_cancel₀ _ hT).symm
        rw [this]; exact valuationRing_isUnitIn_mul hqU hu.2)⟩
      have h2 := Submodule.smul_mem (Submodule.span ξ {x | ∃ q ∈ 𝔞, x = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q}) (⟨_, hqU.1⟩ : ξ) (Submodule.subset_span ⟨q, hq𝔞, rfl⟩)
      have h3 : (⟨_, hqU.1⟩ : ξ) • Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = y := div_mul_cancel₀ _ hT
      rwa [h3] at h2
    · rw [← hB.nonU_add hξloc]
      refine Submodule.span_mono ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hPξ (monomialTerm_mem_logChartAlgebra hq.1.1), fun hu => hq.2 ⟨hq.1, hu⟩⟩
  have hcl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ S = (S : Set L.FormField) ∩ monomialIdeal L e 𝔞 ξ := by
    rw [← hN]
    ext f
    exact ⟨fun hf => ⟨hf.1, hf.2 hSξ⟩, fun hf => ⟨hf.1, fun _ => hf.2⟩⟩
  rw [hLC kk g g.E₀ K L A' r s m t e z hA' S hS ξ hξ hSξ 𝔞 Set.sdiff_subset h𝔞i] at hcl
  refine isMonomialAt_of_eq_span hcl ?_
  rintro _ ⟨q, hq, rfl⟩
  exact monomialsAtPoint_mono hPS (monomialTerm_mem_monomialsAtPoint hq.1)

theorem div_mem_of_mem_monomialMultipleIdeal (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hK : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation) {ξ R : Subalgebra L.valuation.integer L.FormField} (hξ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ξ) {x : L.FormField}
    (hx : x ∈ monomialsAtPoint L ξ) (hRξ : R ≤ ξ) {h : L.FormField} (hh : h ∈ monomialMultipleIdeal L ξ x R) : h / x ∈ ξ := by
  refine (mem_iff_forall_isDiscreteValuationRing_mem hB hK (isDiscretelyValued_valuation L.toDiscreteSubfieldOver) hξ).2 fun ν hν hD => ?_
  obtain ⟨-, hLoc⟩ := hB.spec_iff.1 hν
  by_cases hv : IsInClosedFiber L ν
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hh.2 ν ⟨hLoc.1, hLoc, hv, hD⟩ (hRξ.trans hLoc.1))
    have : h / x = c := by
      rw [← hc]; exact mul_div_cancel_right₀ _ hx.2.1
    rw [this]; exact c.2
  · have hpU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ν L.uniformizerForm := by
      by_contra hn
      exact hv ⟨uniformizerForm_mem ν, hn⟩
    obtain ⟨-, hx0, n, hn⟩ := mem_monomialsAtPoint_iff.1 hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    have hc' : (c : L.FormField) * x = L.uniformizerForm ^ n := hc
    have : h / x = h * c * (L.uniformizerForm⁻¹) ^ n := by
      rw [inv_pow, ← hc']
      have hc0 : (c : L.FormField) ≠ 0 := by
        rintro h0; rw [h0, zero_mul] at hc'; exact pow_ne_zero n uniformizerForm_ne_zero hc'.symm
      field_simp
    rw [this]
    exact ν.mul_mem (ν.mul_mem (hLoc.1 (hRξ hh.1)) (hLoc.1 c.2)) (ν.pow_mem hpU.2.2 n)

theorem exists_div_mem_map_span {ξ R : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {R' : Subalgebra kk K'} (hRξ : R ≤ ξ)
    (hRR' : imageSubalgebra ρ R ≤ R') {T : Set L.FormField} {x : L.FormField} (hT : ∀ t ∈ T, t / x ∈ ξ) {h : L.FormField} (hh : h ∈ Submodule.span R T) :
    ∃ hm : h / x ∈ ξ, ρ ⟨h / x, hm⟩ ∈ Submodule.span R' {z | ∃ t ∈ T, ∃ hm : t / x ∈ ξ, ρ ⟨t / x, hm⟩ = z} := by
  induction hh using Submodule.span_induction with
  | mem y hy => exact ⟨hT y hy, Submodule.subset_span ⟨y, hy, hT y hy, rfl⟩⟩
  | zero =>
    refine ⟨by rw [zero_div]; exact ξ.zero_mem, ?_⟩
    have : (⟨(0 : L.FormField) / x, by rw [zero_div]; exact ξ.zero_mem⟩ : ξ) = 0 := Subtype.ext (zero_div x)
    rw [this, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have hab : (a + b) / x ∈ ξ := by rw [add_div]; exact ξ.add_mem ha1 hb1
    refine ⟨hab, ?_⟩
    have : (⟨(a + b) / x, hab⟩ : ξ) = ⟨a / x, ha1⟩ + ⟨b / x, hb1⟩ := Subtype.ext (add_div a b x)
    rw [this, RingHom.map_add]; exact Submodule.add_mem _ ha2 hb2
  | smul c a _ ha =>
    obtain ⟨ha1, ha2⟩ := ha
    have hc : (c : L.FormField) ∈ ξ := hRξ c.2
    have e1 : (c • a) / x = (c : L.FormField) * (a / x) := mul_div_assoc _ _ _
    have hca : (c • a) / x ∈ ξ := by rw [e1]; exact ξ.mul_mem hc ha1
    refine ⟨hca, ?_⟩
    have : (⟨(c • a) / x, hca⟩ : ξ) = ⟨(c : L.FormField), hc⟩ * ⟨a / x, ha1⟩ := Subtype.ext e1
    rw [this, map_mul]
    exact Submodule.smul_mem _ (⟨_, hRR' (mem_imageSubalgebra (ρ := ρ) ⟨(c : L.FormField), hc⟩ c.2)⟩ : R') ha2
end

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
