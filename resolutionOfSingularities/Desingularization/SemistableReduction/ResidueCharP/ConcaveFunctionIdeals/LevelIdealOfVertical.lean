import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CoherentLevelIdeal
import Desingularization.SemistableReduction.LevelModels.RationalCones.IdealExponentsDualCone
import Desingularization.SemistableReduction.LevelModels.RationalCones.RationalCone
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartExistence
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelTerm
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.OpenSubspace
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

open Classical in
noncomputable def levelIdealOfVertical (L : FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField :=
  fun S => if h : ∃ R ∈ V, IsVertical g R ∧ S = L.restrictSubalgebra R then L.restrictSet (kI h.choose) else (S : Set L.FormField)

theorem levelIdealOfVertical_restrictSubalgebra_of_isVertical (L : FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K)
    (hlev : ∀ R ∈ V, IsVertical g R → IsPointDefinedOverForm L R) {R : Subalgebra g.vE.integer K} (hR : R ∈ V) (hv : IsVertical g R) :
    levelIdealOfVertical L V kI (L.restrictSubalgebra R) = L.restrictSet (kI R) := by
  classical
  have h : ∃ R' ∈ V, IsVertical g R' ∧ L.restrictSubalgebra R = L.restrictSubalgebra R' := ⟨R, hR, hv, rfl⟩
  simp only [levelIdealOfVertical, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have : h.choose = R := by
    generalize h.choose = R' at h1 h2 h3
    rw [hlev R' h1 h2, hlev R hR hv, h3]
  rw [this]

theorem levelIdealOfVertical_apply_of_not_isVertical (L : FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra L.valuation.integer L.FormField}
    (h : ¬ ∃ R ∈ V, IsVertical g R ∧ S = L.restrictSubalgebra R) : levelIdealOfVertical L V kI S = (S : Set L.FormField) := by
  classical
  simp only [levelIdealOfVertical, dif_neg h]

theorem uniformizerForm_mem_nonunitsIn_of_isVertical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : IsVertical g R) : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
  refine ⟨?_, ?_⟩
  · show L.incl L.uniformizerForm ∈ R
    rw [inclusion_uniformizerForm_eq_algebraMap]; exact algebraMap_mem_subalgebra_of_valuation_le_one g R _ L.lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
      have : L.incl (L.uniformizerForm)⁻¹ ∈ R := hinv
      rwa [map_inv₀, inclusion_uniformizerForm_eq_algebraMap] at this
    obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_ground_uniformizer_mul
    apply hv.2
    refine ⟨hv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
      have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
      have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
        rw [← map_pow, hN, map_mul]
      rw [inv_pow, h2]
      have he0 : algebraMap g.Eb K e ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
      field_simp
    rw [h1]
    exact R.mul_mem (algebraMap_mem_subalgebra_of_valuation_le_one g R e he) (R.pow_mem hinv' N)

theorem isUnitIn_uniformizerForm_of_not_isVertical (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : ¬ IsVertical g R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) L.uniformizerForm := by
  have hπR : algebraMap g.Eb K g.π ∈ R := algebraMap_mem_subalgebra_of_valuation_le_one g R _ g.π_lt.le
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h; exact hv ⟨hπR, h⟩
  obtain ⟨y, hy, hπ⟩ := exists_ground_uniformizer_eq_uniformizer_mul L.toDiscreteSubfieldOver
  apply isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion
  rw [inclusion_uniformizerForm_eq_algebraMap]
  have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  refine ⟨algebraMap_mem_subalgebra_of_valuation_le_one g R _ L.lt.le, hϖ, ?_⟩
  have : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [show g.π = L.ϖ * y from hπ, map_mul]
    have hy0 : algebraMap g.Eb K y ≠ 0 := by
      intro h0; apply hU.2.1; rw [show g.π = L.ϖ * y from hπ, map_mul, h0, mul_zero]
    field_simp
  rw [this]; exact R.mul_mem (algebraMap_mem_subalgebra_of_valuation_le_one g R y hy) hU.2.2
end
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem powMonomialClass_single_last {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) :
    powMonomialClass E c (Pi.single (Fin.last r₀) 1) = E (Pi.single (Fin.last r₀) 1) := by
  show E (powExponent c _) = _
  congr 1
  funext j
  by_cases hj : j = Fin.last r₀
  · subst hj; simp [powExponent]
  · simp [powExponent, hj, Pi.single_apply]

theorem exists_nsmul_single_last_mem_idealExponents {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) {Vc : Finset (Fin r → ℤ)}
    {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ} {T : Finset (Finset (Fin r → ℤ))} (hℓ : E (Pi.single (Fin.last r₀) 1) = ℓ)
    (hT : IsUnimodularTriangulation Vc ℓ c T) (ω : (Fin r → ℤ) → ℤ) (k : ℕ) :
    ∃ N : ℕ, N • (Pi.single (Fin.last r₀) (1 : ℤ) : Fin (r₀ + 1) → ℤ) ∈ idealExponents E c T ω k := by
  classical
  refine ⟨(T.biUnion id).sup fun w => (ω w + k).toNat, fun t ht w hw => ?_⟩
  have hN : (ω w + k).toNat ≤ (T.biUnion id).sup fun w => (ω w + k).toNat :=
    Finset.le_sup (f := fun w => (ω w + k).toNat) (Finset.mem_biUnion.2 ⟨t, ht, hw⟩)
  set N := (T.biUnion id).sup fun w => (ω w + k).toNat
  rw [map_nsmul, AddMonoidHom.nsmul_apply, powMonomialClass_single_last, hℓ, ((hT.2.1 t ht).2.1 w hw), nsmul_eq_mul]
  have h1 : ω w + k ≤ (N : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hN)
  have hc : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  push_cast
  nlinarith

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem extendIdeal_restrictSubalgebra_self (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : L.extendIdeal R (L.restrictSubalgebra R : Set L.FormField) = (R : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold FunctionFieldFormOver.extendIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hy
    | zero => exact R.zero_mem
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx
  · intro x hx
    unfold FunctionFieldFormOver.extendIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    have h1 : (1 : K) ∈ L.incl '' (L.restrictSubalgebra R : Set L.FormField) := ⟨1, (L.restrictSubalgebra R).one_mem, map_one _⟩
    have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
end
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem span_idem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) (X : Set K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S X) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S X := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq]

theorem mem_span_coe_of_mem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) {x : K} (hx : x ∈ S) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (S : Set K) :=
  Submodule.subset_span hx
end Desingularization.SemistableReduction.LevelIdeals
