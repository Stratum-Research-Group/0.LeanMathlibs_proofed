import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FullDimensional
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelIdealOfVertical
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.FormMonomials
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CoherentLevelIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.CellCharts
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

def ExistsChartOfGeneralizingStrata : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk) (K : Type u) [Field K]
    [Algebra g.Eb K] (L : FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : FormModel L V) (R : Subalgebra g.vE.integer K),
    IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V → (∀ R' ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R') →
    (∀ R' ∈ V, IsVertical g R' → HasLogCoordOfLevel L R' ∧ stratum g R' ∈ V) → R ∈ V → IsVertical g R →
    ∃ A : Subalgebra L.valuation.integer L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ s.𝒳 ∧
      ∀ R₁ ∈ V, IsVertical g R₁ → L.restrictSubalgebra R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A → stratum g R ≤ stratum g R₁

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem laurentMonomial_mem_monomials_of_forall_mem {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {r₀ m : ℕ} (e : Fin r₀ → Kˣ)
    (he : ∀ i, (e i : K) ∈ Set.range L.incl) (τ : Fin m → Fin r₀ → ℤ) (S₁ : Subalgebra L.valuation.integer L.FormField)
    (hmem : ∀ b ∈ levelMonoid τ, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange L e he) b ∈ S₁) (a : Fin (r₀ + 1) → ℤ) (ha : a ∈ levelMonoid τ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange L e he) a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal S₁ := by
  refine ⟨hmem a ha, Units.ne_zero _, fun z hz => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hp : L.uniformizerForm ∈ S₁ := by
    have := hmem _ (single_last_mem_levelMonoid τ)
    have h1 := prod_coordsOfMemRange_zpow_single_last L e he 1
    rw [one_smul, pow_one] at h1
    rwa [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial, h1] at this
  have hyS : y • L.uniformizerForm ∈ S₁ := by rw [Subalgebra.smul_def, smul_eq_mul]; exact S₁.mul_mem y.2 hp
  obtain ⟨N, hN⟩ := exists_nsmul_single_last_sub_mem_levelMonoid τ a
  refine ⟨hyS, N, Submodule.mem_span_singleton.2 ⟨y ^ N * ⟨_, hmem _ hN⟩, ?_⟩⟩
  rw [smul_pow, ← prod_coordsOfMemRange_zpow_single_last L e he N]
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  rw [mul_assoc, ← prod_coordsOfMemRange_zpow_add]
  congr 3; funext j; simp

theorem pow_mem_monomials {K : Type u} [Field K] [Algebra g.Eb K] {R : Subalgebra g.vE.integer K} {x : K}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R) (c : ℕ) : x ^ c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g K) R := by
  obtain ⟨hxR, hx0, hrad⟩ := hx
  refine ⟨R.pow_mem hxR c, pow_ne_zero c hx0, fun z hz => ?_⟩
  obtain ⟨hzR, N, hN⟩ := hrad hz
  refine ⟨hzR, N * c, ?_⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hN
  refine Submodule.mem_span_singleton.2 ⟨b ^ c, ?_⟩
  rw [pow_mul, ← hb]
  simp only [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow]
  ring
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem laurentMonomial_mem_restrictSet_concaveFunctionIdeal {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : IsVertical g R₁)
    (hst : stratum g R ≤ stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    (hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ (L i).restrictSubalgebra R₁)
    (f : Fin (C.r + 1) → ℤ) (hf : f ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f ∈ (L i).restrictSet (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁) := by
  have hT := hO.2.1 (cellAt i R)
  have hnn : ∀ v ∈ Vc (cellAt i R), 0 ≤ E (powExponent c f) v :=
    nonneg_of_nonneg_on_cells hT (E (powExponent c f)) fun s hs w hw =>
      le_trans (mul_nonneg (Int.natCast_nonneg c) (hk _ s hs w hw)) (hf s hs w hw)
  have hsc : powExponent c f ∈ levelMonoid τ₂ := (hcc.2.2 _).2 hnn
  have hfQ := (mem_levelMonoid_natCast_mul_iff τ₂ c f).2 hsc
  have hx : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f) ∈ levelMonomials (L i) R₁ :=
    ⟨(inclusion_mem_monomials_iff _ _ _).2 (laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem f hfQ), ⟨_, rfl⟩⟩
  have hpw := inclusion_prod_coordsOfMemRange_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he f
  have hm : (L₂ i).incl ((∏ j, levelCoordsOfMemRange (L₂ i) C.e he₂ j ^ (powExponent c f) j : (L₂ i).FormFieldˣ) : (L₂ i).FormField) ∈ levelMonomials (L₂ i) R₁ :=
    ⟨by rw [← hpw]; exact pow_mem_monomials hx.1 c, ⟨_, rfl⟩⟩
  have hmR := levelMonomials_subset_stratum (L₂ i) R (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsc)
  have hle : le (cellAt i R₁) (cellAt i R) :=
    (hS.2.2.2.2.2.2.1 i (cellAt i R) (cellAt i R₁) (hS.2.2.1 i R hRV hRv).1 (hS.2.2.1 i R₁ hR₁V hR₁v).1).2
      ⟨R, hRV, R₁, hR₁V, hRv, hR₁v, rfl, rfl, hst⟩
  show (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f) ∈ concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁
  simp only [concaveFunctionIdeal, if_pos hR₁v]
  refine Submodule.subset_span ⟨hx, _, hm, ?_, fun t ht w hw => ?_⟩
  · show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ ((L i).incl ((∏ j, levelCoordsOfMemRange (L i) C.e he j ^ f j : (L i).FormFieldˣ) : (L i).FormField) ^ c / _)
    rw [hpw, div_self hm.1.2.1]
    exact ⟨R₁.one_mem, one_ne_zero, by rw [inv_one]; exact R₁.one_mem⟩
  · rw [← hS.2.2.2.2.2.2.2 i R hRV R₁ hR₁V hRv hR₁v hle _ hmR w, hcc.2.1 _ hsc,
      ← hO.2.2.2.2.2.1 _ _ hle t ht w hw]
    exact hf _ (hO.2.2.2.1 _ _ hle t ht) _ (Finset.mem_image_of_mem _ hw)
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isUnitIn_of_pow {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {x : K} (hx : x ∈ S) {c : ℕ}
    (hc : 1 ≤ c) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x ^ c)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x := by
  have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_pow (by omega)])
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = x ^ (c - 1) * (x ^ c)⁻¹ := by
    rw [← pow_sub_one_mul (by omega : c ≠ 0) x, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [this]; exact S.mul_mem (S.pow_mem hx _) h.2.2

theorem isUnitIn_mul {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {x y : K}
    (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S y) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x * y) :=
  ⟨S.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact S.mul_mem hx.2.2 hy.2.2⟩

theorem laurentMonomial_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext j; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_nsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (N : ℕ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (N • a) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ^ N := by
  induction N with
  | zero => simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  | succ N ih => rw [succ_nsmul, _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.laurentMonomial_add, ih, pow_succ]

def mulLastExponent {r₀ : ℕ} (c : ℕ) (b : Fin (r₀ + 1) → ℤ) : Fin (r₀ + 1) → ℤ :=
  fun t => if t = Fin.last r₀ then (c : ℤ) * b t else b t

theorem powExponent_mulLastExponent {r₀ : ℕ} (c : ℕ) (b : Fin (r₀ + 1) → ℤ) : powExponent c (mulLastExponent c b) = (c : ℤ) • b := by
  funext t; by_cases ht : t = Fin.last r₀ <;> simp [powExponent, mulLastExponent, ht]

theorem powMonomialClass_mulLastExponent {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (u : (Fin r → ℤ) →+ ℤ) :
    powMonomialClass E c (mulLastExponent c (E.symm u)) = (c : ℤ) • u := by
  show E (powExponent c _) = _
  rw [powExponent_mulLastExponent, map_zsmul, AddEquiv.apply_symm_apply]
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem exists_mem_levelMonoid_isUnitIn_div_monomialForm {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {S : Subalgebra L.valuation.integer L.FormField}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (L.uniformizerIdeal S)) {τ : Fin C.m → Fin C.r → ℤ} (hτ : ∀ s i, L.valuation (C.t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
    (hMonomialEqUnitMulTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm L.valuation) (hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S) (f : L.FormField) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal S) :
    ∃ a ∈ levelMonoid τ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (f / monomialFormUniformizer L C.e a) := by
  obtain ⟨⟨c, a⟩, hq, hc, hU⟩ := hMonomialEqUnitMulTerm L.FormField L.uniformizerIdeal S hpt C f hf
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L hc
  refine ⟨Fin.snoc a n, (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L hτ hn a).1 hq, ?_⟩
  have hu := isUnitIn_algebraMap_div_uniformizer_zpow L S hn
  have e1 : f / monomialFormUniformizer L C.e (Fin.snoc a n) = f / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (c, a) * algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) := by
    rw [monomialTerm_eq_algebraMap_mul_monomialFormUniformizer L C.e c a n]
    have := hu.2.1
    have h2 : monomialFormUniformizer L C.e (Fin.snoc a n) ≠ 0 := formMonomial_ne_zero _ _ _
    field_simp
  rw [e1]
  exact isUnitIn_mul hU hu

theorem mem_span_laurentMonomial_of_generalizing_stratum (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLL : LevelPropertiesOfDiscrete g) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : IsVertical g R₁)
    (hst : stratum g R ≤ stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    {A : Subalgebra (L i).valuation.integer (L i).FormField} {c' d' : ℕ} {y' : Fin c' → (L i).FormField} {W' : Fin d' → (L i).FormField} {a₀ : (L i).E × (Fin C.r → ℤ)}
    {t' : Fin C.m → Fin C.r → (L i).Eˣ} (ht' : ∀ s a, (L i).valuation (t' s a : (L i).E) = (L i).valuation (L i).subfieldUniformizer ^ ((c : ℤ) * τ₂ s a))
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (L i).uniformizerIdeal A (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid (L i).valuation t') y' W' a₀)
    (hS₁A : (L i).restrictSubalgebra R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (hunits : ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R₁), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra (stratum g R₁)) m →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) m)
    (F : Finset (Fin (C.r + 1) → ℤ))
    (hF : ∀ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, ∃ f ∈ F, a - f ∈ dualConeMonoid E c (Vc (cellAt i R)))
    (y : (L i).FormField) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R₁))
    (m : K i) (hm : m ∈ levelMonomials (L₂ i) R₁) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ ((L i).incl y ^ c / m))
    (hineq : ∀ t ∈ T (cellAt i R₁), ∀ w ∈ t, (c : ℤ) * (ω (cellAt i R₁) w + k) ≤ ev i (cellAt i R₁) m w) :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} := by
  classical
  have hc1 : 1 ≤ c := hO.1
  have hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ (L i).restrictSubalgebra R₁ :=
    fun b hb => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.le_of_mem_spec hS₁A (termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC hb)
  have hQ : ∀ a, a ∈ dualConeMonoid E c (Vc (cellAt i R)) ↔ a ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) :=
    fun a => (hcc.2.2 (powExponent c a)).symm.trans (mem_levelMonoid_natCast_mul_iff τ₂ c a).symm
  have hle : le (cellAt i R₁) (cellAt i R) :=
    (hS.2.2.2.2.2.2.1 i (cellAt i R) (cellAt i R₁) (hS.2.2.1 i R hRV hRv).1 (hS.2.2.1 i R₁ hR₁V hR₁v).1).2
      ⟨R, hRV, R₁, hR₁V, hRv, hR₁v, rfl, rfl, hst⟩
  have h6 := hS.2.2.2.2.2.1 i R₁ hR₁V hR₁v
  have h10 := hS.2.2.2.2.2.2.2 i R hRV R₁ hR₁V hRv hR₁v hle
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ((L i).restrictSubalgebra R₁) := ⟨A, hLC.1, hS₁A⟩
  obtain ⟨C'', τ'', φ, hτ'', -, -, hCQ, -, hφu⟩ := exists_logCoordinates_monomialTerm_of_vertical (L i) C.e he ht' hLC
    (ValuedFieldAxioms.logChartGoodAtVerticalPoints (L i).valuation (hLL.valuedFieldFoundations (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver))
    (ValuedFieldAxioms.chartExponentMemUnitFaceGroup (L i).valuation (hLL.valuedFieldFoundations (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) hS₁A (uniformizerForm_mem_nonunitsIn_restrictSubalgebra_of_isVertical (L i) hR₁v)
  obtain ⟨a'', ha'', hU''⟩ := exists_mem_levelMonoid_isUnitIn_div_monomialForm (L i) C'' hτ''
    (ValuedFieldAxioms.monomialEqUnitMulTerm (L i).valuation (hLL.valuedFieldFoundations (L i).toDiscreteSubfieldOver) (hLL.inf (L i).toDiscreteSubfieldOver)) hpt y hy
  rw [hCQ] at ha''
  obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha''
  have huq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) := by
    have h2 := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.isUnitIn_mul hU'' (isUnitIn_inv (hφu q))
    have hne1 : monomialFormUniformizer (L i) C''.e (φ q) ≠ 0 := formMonomial_ne_zero _ _ _
    have hne2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q ≠ 0 := Units.ne_zero _
    have : y / monomialFormUniformizer (L i) C''.e (φ q) * (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q / monomialFormUniformizer (L i) C''.e (φ q))⁻¹ =
        y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q := by field_simp
    exact this ▸ h2
  have hsq : powExponent c q ∈ levelMonoid τ₂ := (mem_levelMonoid_natCast_mul_iff τ₂ c q).1 hq
  have hpwq := inclusion_prod_coordsOfMemRange_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he q
  have hxq : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g (K i)) R₁ :=
    (inclusion_mem_monomials_iff _ _ _).2 (laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem q hq)
  have hmq1 : (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c q) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField) ∈
      levelMonomials (L₂ i) (stratum g R₁) :=
    levelMonomials_subset_stratum _ _ ⟨hpwq ▸ pow_mem_monomials hxq c, ⟨_, rfl⟩⟩
  have hm1 : m ∈ levelMonomials (L₂ i) (stratum g R₁) := levelMonomials_subset_stratum _ _ hm
  have hratio : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₁ (m / (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c q) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField)) := by
    have h1 := isUnitIn_mul_of_isUnitIn_valuedField (isUnitIn_inv_of_isUnitIn hU) (isUnitIn_pow (isUnitIn_inclusion_of_isUnitIn_restrict (L i) R₁ huq) c)
    have hm0 : m ≠ 0 := hm.1.2.1
    have hy0 : (L i).incl y ≠ 0 := hy.2.1 ∘ fun h0 => (L i).incl.injective (by rw [h0, map_zero])
    have hq0 : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) ≠ 0 :=
      (map_ne_zero _).2 (Units.ne_zero _)
    have : ((L i).incl y ^ c / m)⁻¹ * ((L i).incl (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q)) ^ c =
        m / (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c q) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField) := by
      rw [← hpwq, map_div₀, div_pow, inv_div]
      show m / (L i).incl y ^ c * ((L i).incl y ^ c / (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q) ^ c) = _
      rw [div_mul_div_comm, mul_comm ((L i).incl y ^ c), mul_div_mul_right _ _ (pow_ne_zero c hy0)]
      rfl
    rwa [this] at h1
  have hevq := (h6.1 m hm1 _ hmq1).2.2 (isUnitIn_mono (le_stratum g R₁) hratio)
  have hmqR := levelMonomials_subset_stratum _ _ (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsq)
  have hφ : ∀ t ∈ T (cellAt i R₁), ∀ w ∈ t, (c : ℤ) * (ω (cellAt i R₁) w + k) ≤ powMonomialClass E c q (gm (cellAt i R₁) (cellAt i R) w) := by
    intro t ht w hw
    have := hineq t ht w hw
    rw [hevq, ← h10 _ hmqR w, hcc.2.1 _ hsq] at this
    exact this
  obtain ⟨u, hu, hu0⟩ := hS.1.2.2.2.1 _ _ hle
  have hxQ : mulLastExponent c (E.symm u) ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
    refine (hQ _).1 fun v hv => ?_
    show 0 ≤ powMonomialClass E c (mulLastExponent c (E.symm u)) v
    rw [powMonomialClass_mulLastExponent, AddMonoidHom.smul_apply, smul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg c) (hu v hv)
  have hug : ∀ w, u (gm (cellAt i R₁) (cellAt i R) w) = 0 := by
    intro w
    obtain ⟨a, ha0, ha⟩ := Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata.isFullDimensional_of_isStrataComplex hS (cellAt i R₁) w
    have h1 : ∀ z ∈ Submodule.span ℤ (Vc (cellAt i R₁) : Set (Fin (r (cellAt i R₁)) → ℤ)),
        u (gm (cellAt i R₁) (cellAt i R) z) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ((hu0 _).1 (Finset.mem_image_of_mem _ hz)).2
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_zsmul, map_zsmul, hx, smul_zero]
    have := h1 _ ha
    rw [map_zsmul, map_zsmul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha0
  have hsx : powExponent c (mulLastExponent c (E.symm u)) ∈ levelMonoid τ₂ := (mem_levelMonoid_natCast_mul_iff τ₂ c _).1 hxQ
  have hpwx := inclusion_prod_coordsOfMemRange_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he (mulLastExponent c (E.symm u))
  have hxx : (L i).incl (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u))) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (groundConstantIdealOnBase g (K i)) R₁ :=
    (inclusion_mem_monomials_iff _ _ _).2 (laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem _ hxQ)
  have hmx1 : (L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c (mulLastExponent c (E.symm u))) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField) ∈
      levelMonomials (L₂ i) (stratum g R₁) :=
    levelMonomials_subset_stratum _ _ ⟨hpwx ▸ pow_mem_monomials hxx c, ⟨_, rfl⟩⟩
  have hmxR := levelMonomials_subset_stratum _ _ (inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L₂ i) R hRv C he₂ τ₂ hτ₂ _ hsx)
  have hevx : ev i (cellAt i R₁) ((L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c (mulLastExponent c (E.symm u))) t : (L₂ i).FormFieldˣ) :
      (L₂ i).FormField)) = 0 := by
    refine AddMonoidHom.ext fun w => ?_
    rw [← h10 _ hmxR w, hcc.2.1 _ hsx, powExponent_mulLastExponent, map_zsmul, AddEquiv.apply_symm_apply, AddMonoidHom.smul_apply, hug,
      smul_zero, AddMonoidHom.zero_apply]
  have hone : (1 : K i) ∈ levelMonomials (L₂ i) (stratum g R₁) := Desingularization.SemistableReduction.LevelIdeals.PolyhedralComplexOfStrata.one_mem_levelMonomials hm1
  have hev1 : ev i (cellAt i R₁) 1 = 0 := by
    have := (h6.1 1 hone 1 hone).1
    rw [mul_one] at this
    calc ev i (cellAt i R₁) 1 = ev i (cellAt i R₁) 1 + ev i (cellAt i R₁) 1 - ev i (cellAt i R₁) 1 := by abel
      _ = 0 := by rw [← this, sub_self]
  have hUx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R₁)
      ((L₂ i).incl ((∏ t, levelCoordsOfMemRange (L₂ i) C.e he₂ t ^ (powExponent c (mulLastExponent c (E.symm u))) t : (L₂ i).FormFieldˣ) : (L₂ i).FormField)) := by
    have := (h6.1 _ hmx1 1 hone).2.1 (by rw [hevx, hev1])
    rwa [div_one] at this
  have hUx' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u))) := by
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra (stratum g R₁)) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u)) ^ c) :=
      isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion (L i) _ (by rw [map_pow]; exact hpwx ▸ hUx)
    have h2 := hunits _ (by
      rw [← laurentMonomial_nsmul]
      exact laurentMonomial_mem_monomials_of_forall_mem (L i) C.e he _ _ hmem _ (AddSubmonoid.nsmul_mem _ hxQ c)) h1
    exact isUnitIn_of_pow (hmem _ hxQ) hc1 h2
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  obtain ⟨N, hN⟩ := exists_le_add_mul_of_le_on_face (ωj := fun w => (c : ℤ) * (ω (cellAt i R₁) w + k))
    (ωi := fun w => (c : ℤ) * (ω (cellAt i R) w + k)) (gm (cellAt i R₁) (cellAt i R)) (hO.2.1 (cellAt i R))
    (hO.2.2.2.2.1 _ _ hle) (fun s hs v hv => by rw [hO.2.2.2.2.2.1 _ _ hle s hs v hv]) ((c : ℤ) • u)
    (fun v hv => by rw [AddMonoidHom.smul_apply, smul_eq_mul]; exact mul_nonneg (Int.natCast_nonneg c) (hu v hv))
    (fun v => by rw [hu0 v, AddMonoidHom.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc0])
    (powMonomialClass E c q) hφ
  have hqx : q + N • mulLastExponent c (E.symm u) ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k := by
    intro t ht w hw
    have := hN t ht w hw
    rw [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, powMonomialClass_mulLastExponent, nsmul_eq_mul]
    rw [AddMonoidHom.smul_apply, smul_eq_mul] at this
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul] at *
    linarith
  obtain ⟨f, hfF, hd⟩ := hF _ hqx
  have hdQ := (hQ _).1 hd
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • mulLastExponent c (E.symm u) - f) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f =
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u)) ^ N := by
    rw [← _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.laurentMonomial_add, sub_add_cancel, _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.laurentMonomial_add, laurentMonomial_nsmul]
  have hq0 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q ≠ 0 := Units.ne_zero _
  have hx0 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u)) ≠ 0 := Units.ne_zero _
  have heq : y = (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q *
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • mulLastExponent c (E.symm u) - f) *
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u)))⁻¹ ^ N) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f := by
    rw [mul_assoc (y / _ * _), mul_comm ((_)⁻¹ ^ N), ← mul_assoc (y / _ * _), mul_assoc (y / _), h1]
    field_simp
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hx0), mul_one]
  have hcoef : y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q *
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • mulLastExponent c (E.symm u) - f) *
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u)))⁻¹ ^ N ∈ (L i).restrictSubalgebra R₁ :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ huq.1 (hmem _ hdQ)) (Subalgebra.pow_mem _ hUx'.2.2 N)
  rw [heq]
  have : (y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) q *
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (q + N • mulLastExponent c (E.symm u) - f) *
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) (mulLastExponent c (E.symm u)))⁻¹ ^ N) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f =
      (⟨_, hcoef⟩ : (L i).restrictSubalgebra R₁) • Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hfF, rfl⟩)
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem restrictSet_concaveFunctionIdeal_eq_span_laurentMonomial (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (hLL : LevelPropertiesOfDiscrete g) {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)} {c : ℕ}
    {T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))} {ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ}
    {L : ∀ i, FunctionFieldForm g (K i)} {k : ℕ}
    (hS : IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (hO : IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω)
    (hk : ∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) (i : Fin h) (hϖ : (L i).ϖ ^ c = (L₂ i).ϖ)
    {R R₁ : Subalgebra g.vE.integer (K i)} (hRV : R ∈ V i) (hRv : IsVertical g R) (hR₁V : R₁ ∈ V i) (hR₁v : IsVertical g R₁)
    (hFF₀ : FormOfExtendedSubmoduleEq.{u}) (hP₁ : IsPointDefinedOverForm (L i) R₁) (hst : stratum g R ≤ stratum g R₁) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g (K i) R))
    (he₂ : ∀ a, (C.e a : K i) ∈ Set.range (L₂ i).incl) (he : ∀ a, (C.e a : K i) ∈ Set.range (L i).incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s a, g.vE (C.t s a : g.Eb) = g.vE (L₂ i).ϖ ^ τ₂ s a)
    (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin (r (cellAt i R)) → ℤ) →+ ℤ))
    (hcc : IsCellChart (L₂ i) C.e he₂ τ₂ (Vc (cellAt i R)) (ℓ (cellAt i R)) (ev i (cellAt i R)) E)
    {A : Subalgebra (L i).valuation.integer (L i).FormField} {c' d' : ℕ} {y' : Fin c' → (L i).FormField} {W' : Fin d' → (L i).FormField} {a₀ : (L i).E × (Fin C.r → ℤ)}
    {t' : Fin C.m → Fin C.r → (L i).Eˣ} (ht' : ∀ s a, (L i).valuation (t' s a : (L i).E) = (L i).valuation (L i).subfieldUniformizer ^ ((c : ℤ) * τ₂ s a))
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (L i).uniformizerIdeal A (fun j => levelCoordsOfMemRange (L i) C.e he (Fin.castSucc j)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid (L i).valuation t') y' W' a₀)
    (hS₁A : (L i).restrictSubalgebra R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    (hunits : ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R₁), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra (stratum g R₁)) m →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ((L i).restrictSubalgebra R₁) m)
    (F : Finset (Fin (C.r + 1) → ℤ)) (hFsub : ↑F ⊆ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k)
    (hF : ∀ a ∈ idealExponents E c (T (cellAt i R)) (ω (cellAt i R)) k, ∃ f ∈ F, a - f ∈ dualConeMonoid E c (Vc (cellAt i R))) :
    (L i).restrictSet (concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} := by
  have hmem : ∀ b ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) b ∈ (L i).restrictSubalgebra R₁ :=
    fun b hb => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties.le_of_mem_spec hS₁A (termOfMemRange_mem_of_isLogChart (L i) C.e he ht' hLC hb)
  set I' := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ((L i).restrictSubalgebra R₁) {z | ∃ f ∈ F, z = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (levelCoordsOfMemRange (L i) C.e he) f} with hI'
  apply Set.Subset.antisymm
  · have hsub : concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁ ⊆ (L i).extendIdeal R₁ I' := by
      simp only [concaveFunctionIdeal, if_pos hR₁v]
      apply Submodule.span_mono
      rintro x ⟨hxM, m, hm, hU, hineq⟩
      obtain ⟨hxMo, y, rfl⟩ := hxM
      exact ⟨y, mem_span_laurentMonomial_of_generalizing_stratum p hLL hS hO i hϖ hRV hRv hR₁V hR₁v hst C he₂ he τ₂ hτ₂ E hcc ht' hLC hS₁A hunits F hF y
        ((inclusion_mem_monomials_iff _ _ _).1 hxMo) m hm hU hineq, rfl⟩
    have hFF := hFF₀ kk g (K i) (L i) R₁ (Or.inr ⟨hR₁v, hP₁⟩) I' (span_span _ _)
    intro x hx
    have : x ∈ (L i).restrictSet ((L i).extendIdeal R₁ I') := hsub hx
    rwa [hFF] at this
  · intro x hx
    show (L i).incl x ∈ concaveFunctionIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i) R₁
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact laurentMonomial_mem_restrictSet_concaveFunctionIdeal hS hO hk i hϖ hRV hRv hR₁V hR₁v hst C he₂ he τ₂ hτ₂ E hcc hmem f (hFsub hf)
    | zero => rw [map_zero]; simp only [concaveFunctionIdeal, if_pos hR₁v]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]; simp only [concaveFunctionIdeal, if_pos hR₁v] at hx hy ⊢; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; simp only [concaveFunctionIdeal, if_pos hR₁v] at hx ⊢
      exact Submodule.smul_mem _ (⟨(L i).incl a, a.2⟩ : R₁) hx
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem mem_levelMonoid_of_mem_idealExponents {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ : FunctionFieldForm g K}
    {r₀ m r : ℕ} {e : Fin r₀ → Kˣ} {he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl} {τ₂ : Fin m → Fin r₀ → ℤ}
    {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {evj : K → ((Fin r → ℤ) →+ ℤ)}
    {E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)} (hcc : IsCellChart L₂ e he₂ τ₂ Vc ℓ evj E) {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (hT : IsUnimodularTriangulation Vc ℓ c T) {ω : (Fin r → ℤ) → ℤ} {k : ℕ}
    (hk : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ω w + k) {f : Fin (r₀ + 1) → ℤ} (hf : f ∈ idealExponents E c T ω k) :
    f ∈ levelMonoid (fun s a => (c : ℤ) * τ₂ s a) := by
  have hnn : ∀ v ∈ Vc, 0 ≤ E (powExponent c f) v :=
    nonneg_of_nonneg_on_cells hT (E (powExponent c f)) fun s hs w hw =>
      le_trans (mul_nonneg (Int.natCast_nonneg c) (hk s hs w hw)) (hf s hs w hw)
  exact (mem_levelMonoid_natCast_mul_iff τ₂ c f).2 ((hcc.2.2 _).2 hnn)

theorem isUnitIn_left_of_mul {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {a b : K}
    (ha : a ∈ S) (hb : b ∈ S) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (a * b)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a := by
  have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact S.mul_mem hb h.2.2

theorem span_eq_of_isUnitIn_mem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) {X : Set K} (hX : X ⊆ S)
    {x₀ : K} (hx₀ : x₀ ∈ X) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x₀) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S X = (S : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hX hx
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact S.mul_mem a.2 hx
  · intro x hx
    have : x = (⟨x * x₀⁻¹, S.mul_mem hx hU.2.2⟩ : S) • x₀ := by
      rw [Subalgebra.smul_def, smul_eq_mul]; show x = x * x₀⁻¹ * x₀
      rw [mul_assoc, inv_mul_cancel₀ hU.2.1, mul_one]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hx₀)

theorem isUnitIn_pow {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {x : K}
    (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x) (n : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x ^ n) :=
  ⟨S.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact S.pow_mem hx.2.2 n⟩
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
