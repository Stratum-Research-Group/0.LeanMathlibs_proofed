import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeparatingTrace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartAscentHenselRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExtensionSameResidue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_mul_sub_one_lt_one {a b : Ω} (ha : w (a - 1) < 1) (hb : w (b - 1) < 1) : w (a * b - 1) < 1 := by
  have hb1 : w b = 1 := by
    have : b = 1 + (b - 1) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hb), map_one]
  have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [this]
  exact Valuation.map_add_lt _ (by rw [map_mul, hb1, mul_one]; exact ha) hb

theorem isSeparable_of_mem {K : IntermediateField k Ω} {M : IntermediateField K Ω} [Algebra.IsSeparable K M]
    {x : Ω} (hx : x ∈ M) : IsSeparable K x := by
  have h := Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : M)
  have e : minpoly K x = minpoly K (⟨x, hx⟩ : M) := minpoly.algHom_eq M.val M.val.injective ⟨x, hx⟩
  unfold IsSeparable; rw [e]; exact h

variable [IsAlgClosed Ω]

theorem henselizationHasPrimitiveHenselRoot_of_chartExtends (hN : ChartRingsNormal k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w) : HenselizationHasPrimitiveHenselRoot k Ω w := by
  classical
  intro K C s hs
  have hKR : C.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := fun x hx => C.mem_field_of_mem_ring hx
  have hw' : ∀ f : s, ∃ G θ₀ θ, IsHenselRoot w C.R G θ₀ θ ∧ (f : Ω) ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) :=
    fun f => exists_isHenselRoot_of_mem_localHenselization C (hs f.2)
  choose G θ₀ θ hH hf using hw'
  set M : IntermediateField K Ω := adjoin K (Set.range θ) with hMdef
  have hθM : ∀ f, θ f ∈ M := fun f => subset_adjoin K _ ⟨f, rfl⟩
  have hKM : ∀ x ∈ K, x ∈ M := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  haveI : FiniteDimensional K M :=
    finiteDimensional_adjoin fun x ⟨f, hfx⟩ => hfx ▸ (hH f).isIntegral_intermediateField hKR
  haveI : Algebra.IsSeparable K M :=
    (isSeparable_adjoin_iff_isSeparable _ _).2 fun x ⟨f, hfx⟩ => hfx ▸ (hH f).isSeparable hKR
  have hMk : ∀ (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω), B ≤ (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) →
      localizationAtCenterSubalgebra w B ≤ (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := fun B hB => centerSubalgebra_le_restrictScalars hB
  have hsM : ∀ f : s, (f : Ω) ∈ M := by
    intro f
    have h1 : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ f} ≤ (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) :=
      sup_le (fun x hx => hKM x (C.mem_field_of_mem_ring hx)) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (hθM f)))
    exact hMk _ h1 (hf f)
  set L : IntermediateField K Ω := adjoin K (s : Set Ω) with hLdef
  have hLM : L ≤ M := by
    rw [hLdef, adjoin_le_iff]; intro x hx; exact hsM ⟨x, hx⟩
  haveI : FiniteDimensional K L := finiteDimensional_adjoin fun x hx =>
    (Algebra.IsIntegral.isIntegral (R := K) (⟨x, hsM ⟨x, hx⟩⟩ : M)).map M.val
  haveI : Algebra.IsSeparable K L :=
    (isSeparable_adjoin_iff_isSeparable _ _).2 fun x hx => isSeparable_of_mem (hsM ⟨x, hx⟩)
  have hsep : ∀ f : s, ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ C.R) ∧ w (P.eval (θ f) - 1) < 1 ∧
      ∀ β, (G f).eval β = 0 → β ≠ θ f → w (P.eval β) < 1 :=
    fun f => exists_polynomial_separating_isHenselRoot (fun x hx => C.valuation_le_one hx) C.centerSubalgebra_ring (hH f)
  choose P hPc hP1 hPβ using hsep
  have heM : ∀ f, (P f).eval (θ f) ∈ M := fun f =>
    eval_mem_of_coeff_mem (R := (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) (fun i => hKM _ (C.mem_field_of_mem_ring (hPc f i))) (hθM f)
  set Θ : M := ∏ f, ⟨(P f).eval (θ f), heM f⟩ with hΘ
  have hΘv : (Θ : Ω) = ∏ f, (P f).eval (θ f) := by
    rw [hΘ]; exact map_prod M.val _ _
  have hΘint : IsIntegral C.R (Θ : Ω) := by
    set I := (integralClosure C.R Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) with hI
    have hmem : ∀ x, x ∈ I ↔ IsIntegral C.R x := fun x => mem_integralClosure_iff _ _
    rw [← hmem, hΘv]
    refine prod_mem fun f _ => eval_mem_of_coeff_mem (fun i => (hmem _).2 ?_) ((hmem _).2 ((hH f).isIntegral))
    exact isIntegral_algebraMap (R := C.R) (x := (⟨_, hPc f i⟩ : C.R))
  have hΘ1 : w ((Θ : Ω) - 1) < 1 := by
    rw [hΘv]
    exact Finset.prod_induction _ (fun x => w (x - 1) < 1) (fun a b ha hb => valuation_mul_sub_one_lt_one ha hb)
      (by rw [sub_self, map_zero]; exact zero_lt_one) fun f _ => hP1 f
  have hΘρ : ∀ ρ : M →ₐ[K] Ω, ρ ≠ M.val → w (ρ Θ) < 1 := by
    intro ρ hρ
    have hex : ∃ f, ρ ⟨θ f, hθM f⟩ ≠ θ f := by
      by_contra hno
      push Not at hno
      apply hρ
      apply adjoin_algHom_ext
      rintro x ⟨f, rfl⟩
      exact hno f
    obtain ⟨f, hfne⟩ := hex
    have hroot : ∀ g, (G g).eval (ρ ⟨θ g, hθM g⟩) = 0 := fun g =>
      (algHom_apply_eq_eval ρ (fun i => C.mem_field_of_mem_ring ((hH g).2.1 i)) ⟨θ g, hθM g⟩ 0
        (by simp only [ZeroMemClass.coe_zero]; exact ((hH g).2.2.2.1).symm)).symm.trans (map_zero ρ)
    have hval : ∀ g, ρ ⟨(P g).eval (θ g), heM g⟩ = (P g).eval (ρ ⟨θ g, hθM g⟩) := fun g =>
      algHom_apply_eq_eval ρ (fun i => C.mem_field_of_mem_ring (hPc g i)) _ _ rfl
    have hle : ∀ g, w (ρ ⟨(P g).eval (θ g), heM g⟩) ≤ 1 := fun g => by
      rw [hval]
      exact valuation_eval_le_one (fun i => C.valuation_le_one (hPc g i))
        (valuation_le_one_of_monic_of_eval_eq_zero (hH g).1 (fun i => C.valuation_le_one ((hH g).2.1 i)) (hroot g))
    have hlt : w (ρ ⟨(P f).eval (θ f), heM f⟩) < 1 := by
      rw [hval]; exact hPβ f _ (hroot f) hfne
    rw [hΘ, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one' fun g _ => hle g)) hlt
  obtain ⟨t, htint, ht1, htσ⟩ := exists_separating_isIntegral_of_le C L M hLM Θ hΘint hΘ1 hΘρ
  obtain ⟨hHt, hKt⟩ := isHenselRoot_minpoly_and_adjoin_eq hN C L t htint ht1 htσ
  refine ⟨_, 1, t, hHt, ?_, by rw [natDegree_map], ?_⟩
  · rw [← restrictScalars_adjoin_eq_sup, ← restrictScalars_adjoin_eq_sup, hKt]
  · intro f hfK hfl
    obtain ⟨Ct, hCtR, -⟩ := hU K _ C _ 1 t rfl hHt
    have hle : C.R ≤ Ct.R := by rw [hCtR]; exact le_sup_left.trans (le_centerSubalgebra _)
    have := mem_ring_of_mem_localHenselization hN Ct hfK (localHenselization_mono hle hfl)
    rw [hCtR] at this; exact this

end PrimitiveHenselRoot
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PrimitiveHenselRoot

theorem henselizationHasPrimitiveHenselRoot_of_chartRingsNormal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hN : ChartRingsNormal k Ω w) : HenselizationHasPrimitiveHenselRoot k Ω w :=
  henselizationHasPrimitiveHenselRoot_of_chartExtends hN (chartExtendsAlongHenselRoot_of_chartRingsNormal chartExtendsSameResidue hN)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
