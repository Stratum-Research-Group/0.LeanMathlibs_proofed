import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealOfVertical
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FullDimensional

open scoped NNReal BigOperators

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem formTerm_mem_formMonomials_of_mem {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {r₀ m : ℕ} (e : Fin r₀ → Kˣ)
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

theorem pow_mem_monomials_of_mem_polytopeMonoid {K : Type u} [Field K] [Algebra g.Eb K] {R : Subalgebra g.vE.integer K} {x : K}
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
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem concaveFunctionIdeal_sup {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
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
    ⟨(inclusion_mem_monomials_iff _ _ _).2 (formTerm_mem_formMonomials_of_mem (L i) C.e he _ _ hmem f hfQ), ⟨_, rfl⟩⟩
  have hpw := inclusion_prod_coordsOfMemRange_zpow_pow (L₂ i) (L i) c hϖ C.e he₂ he f
  have hm : (L₂ i).incl ((∏ j, levelCoordsOfMemRange (L₂ i) C.e he₂ j ^ (powExponent c f) j : (L₂ i).FormFieldˣ) : (L₂ i).FormField) ∈ levelMonomials (L₂ i) R₁ :=
    ⟨by rw [← hpw]; exact pow_mem_monomials_of_mem_polytopeMonoid hx.1 c, ⟨_, rfl⟩⟩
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
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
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

theorem isUnitIn_mul_left {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {x y : K}
    (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S y) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x * y) :=
  ⟨S.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact S.mul_mem hx.2.2 hy.2.2⟩

theorem laurentMonomial_add_eq_mul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e b := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext j; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_nsmul_eq_pow {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (N : ℕ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (N • a) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e a ^ N := by
  induction N with
  | zero => simp [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial]
  | succ N ih => rw [succ_nsmul, laurentMonomial_add_eq_mul, ih, pow_succ]

def liftToFormModel {r₀ : ℕ} (c : ℕ) (b : Fin (r₀ + 1) → ℤ) : Fin (r₀ + 1) → ℤ :=
  fun t => if t = Fin.last r₀ then (c : ℤ) * b t else b t

theorem powExponent_lift {r₀ : ℕ} (c : ℕ) (b : Fin (r₀ + 1) → ℤ) : powExponent c (liftToFormModel c b) = (c : ℤ) • b := by
  funext t; by_cases ht : t = Fin.last r₀ <;> simp [powExponent, liftToFormModel, ht]

theorem powMonomialClass_lift {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) (c : ℕ) (u : (Fin r → ℤ) →+ ℤ) :
    powMonomialClass E c (liftToFormModel c (E.symm u)) = (c : ℤ) • u := by
  show E (powExponent c _) = _
  rw [powExponent_lift, map_zsmul, AddEquiv.apply_symm_apply]
end
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem monomialEqUnitMulTerm_levelMonomial {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {S : Subalgebra L.valuation.integer L.FormField}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (L.uniformizerIdeal S)) {τ : Fin C.m → Fin C.r → ℤ} (hτ : ∀ s i, L.valuation (C.t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
    (hMF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm L.valuation) (hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint S) (f : L.FormField) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal S) :
    ∃ a ∈ levelMonoid τ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (f / levelTerm L C.e a) := by
  obtain ⟨⟨c, a⟩, hq, hc, hU⟩ := hMF L.FormField L.uniformizerIdeal S hpt C f hf
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L hc
  refine ⟨Fin.snoc a n, (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L hτ hn a).1 hq, ?_⟩
  have hu := isUnitIn_algebraMap_div_uniformizer_zpow L S hn
  have e1 : f / levelTerm L C.e (Fin.snoc a n) = f / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C.e (c, a) * algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) := by
    rw [monomialTerm_eq_algebraMap_mul_levelTerm L C.e c a n]
    have := hu.2.1
    have h2 : levelTerm L C.e (Fin.snoc a n) ≠ 0 := levelTerm_ne_zero _ _ _
    field_simp
  rw [e1]
  exact isUnitIn_mul hU hu
end
end Desingularization.SemistableReduction.LevelIdeals

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

theorem idealExponents_subset_levelMonoid {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L₂ : FunctionFieldForm g K}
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

theorem isUnitIn_left_of_isUnitIn_mul {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {a b : K}
    (ha : a ∈ S) (hb : b ∈ S) (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (a * b)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S a := by
  have ha0 : a ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact S.mul_mem hb h.2.2

theorem span_eq_top_of_isUnitIn {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) {X : Set K} (hX : X ⊆ S)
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

theorem isUnitIn_pow_of_isUnitIn {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {S : Subalgebra vk.integer K} {x : K}
    (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x) (n : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x ^ n) :=
  ⟨S.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact S.pow_mem hx.2.2 n⟩
end Desingularization.SemistableReduction.LevelIdeals
