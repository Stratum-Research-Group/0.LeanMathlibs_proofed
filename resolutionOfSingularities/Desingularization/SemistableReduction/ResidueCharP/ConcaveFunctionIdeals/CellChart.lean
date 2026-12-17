import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelCoordinatesPowers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def IsCellChart (L₂ : FunctionFieldForm g K) {r₀ m r : ℕ} (e : Fin r₀ → Kˣ) (he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl)
    (τ₂ : Fin m → Fin r₀ → ℤ) (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (evj : K → ((Fin r → ℤ) →+ ℤ))
    (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) : Prop :=
  E (Pi.single (Fin.last r₀) 1) = ℓ ∧
  (∀ b ∈ levelMonoid τ₂, evj (L₂.incl ((∏ i, levelCoordsOfMemRange L₂ e he₂ i ^ b i : L₂.FormFieldˣ) : L₂.FormField)) = E b) ∧
  (∀ b, b ∈ levelMonoid τ₂ ↔ ∀ v ∈ Vc, 0 ≤ E b v)

theorem prod_coordsOfMemRange_zpow_add (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a b : Fin (r + 1) → ℤ) :
    ((∏ i, levelCoordsOfMemRange L e he i ^ (a + b) i : L.FormFieldˣ) : L.FormField) =
      ((∏ i, levelCoordsOfMemRange L e he i ^ a i : L.FormFieldˣ) : L.FormField) * ((∏ i, levelCoordsOfMemRange L e he i ^ b i : L.FormFieldˣ) : L.FormField) := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem prod_coordsOfMemRange_zpow_single_last (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (n : ℕ) :
    ((∏ i, levelCoordsOfMemRange L e he i ^ (n • (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ)) i : L.FormFieldˣ) : L.FormField) = L.uniformizerForm ^ n := by
  classical
  rw [Finset.prod_eq_single (Fin.last r)]
  · simp [levelCoordsOfMemRange_last]
  · intro i _ hi; simp [Pi.single_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem prod_coordsOfMemRange_zpow_mem_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (C.r + 1) → ℤ) (ha : a ∈ levelMonoid τ) :
    ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField) ∈ L.restrictSubalgebra R := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using (L.restrictSubalgebra R).one_mem
  · exact (prod_coordsOfMemRange_zpow_mem_nonunitsIn_of_ne_zero L R hV C he τ hτ a ha ha0).1

theorem inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (C.r + 1) → ℤ) (ha : a ∈ levelMonoid τ) :
    L.incl ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField) ∈ levelMonomials L R := by
  refine ⟨(inclusion_mem_monomials_iff L R _).2 ⟨prod_coordsOfMemRange_zpow_mem_restrictSubalgebra L R hV C he τ hτ a ha, Units.ne_zero _, fun z hz => ?_⟩, ⟨_, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := (mem_span_singleton_iff_exists_mul (L.restrictSubalgebra R) _ _).1 hz
  have hp : L.uniformizerForm ∈ L.restrictSubalgebra R := by
    have := prod_coordsOfMemRange_zpow_mem_restrictSubalgebra L R hV C he τ hτ _ (single_last_mem_levelMonoid τ)
    have h1 := prod_coordsOfMemRange_zpow_single_last L C.e he 1
    rw [one_smul, pow_one] at h1
    rwa [h1] at this
  obtain ⟨n, hn⟩ := exists_nsmul_single_last_sub_mem_levelMonoid τ a
  refine ⟨(L.restrictSubalgebra R).mul_mem hy hp, n, (mem_span_singleton_iff_exists_mul (L.restrictSubalgebra R) _ _).2
    ⟨y ^ n * ((∏ i, levelCoordsOfMemRange L C.e he i ^ (n • (Pi.single (Fin.last C.r) (1 : ℤ) : Fin (C.r + 1) → ℤ) - a) i : L.FormFieldˣ) : L.FormField),
      (L.restrictSubalgebra R).mul_mem ((L.restrictSubalgebra R).pow_mem hy n) (prod_coordsOfMemRange_zpow_mem_restrictSubalgebra L R hV C he τ hτ _ hn), ?_⟩⟩
  rw [mul_pow, ← prod_coordsOfMemRange_zpow_single_last L C.e he n, mul_assoc, ← prod_coordsOfMemRange_zpow_add]
  congr 4; funext i; simp

theorem isUnitIn_mono {R S : Subalgebra g.vE.integer K} (h : R ≤ S) {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_mul_of_isUnitIn_valuedField {R : Subalgebra g.vE.integer K} {x y : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv_of_isUnitIn {R : Subalgebra g.vE.integer K} {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_pow {R : Subalgebra g.vE.integer K} {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) (n : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 n⟩

theorem eq_extendIdeal_span_idealExponents_monomials (L₂ L : FunctionFieldForm g K) (c : ℕ) (hϖ : L.ϖ ^ c = L₂.ϖ)
    (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R)) (he₂ : ∀ i, (C.e i : K) ∈ Set.range L₂.incl)
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ₂ : Fin C.m → Fin C.r → ℤ)
    (hτ₂ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ ((c : ℤ) * τ₂ s i))
    (hC' : ∀ f₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R), ∃ a ∈ levelMonoid (fun s i => (c : ℤ) * τ₂ s i),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) (f₀ / ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)))
    {r : ℕ} (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (T : Finset (Finset (Fin r → ℤ))) (ω : (Fin r → ℤ) → ℤ) (k : ℕ)
    (evj : K → ((Fin r → ℤ) →+ ℤ)) (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ))
    (hcc : IsCellChart L₂ C.e he₂ τ₂ Vc ℓ evj E) (hT : IsUnimodularTriangulation Vc ℓ c T)
    (hk : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ω w + k)
    (hev : ∀ m ∈ levelMonomials L₂ (stratum g R), ∀ m' ∈ levelMonomials L₂ (stratum g R),
      (evj m = evj m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R) (m / m')))
    (𝔨R : Set K)
    (h𝔨 : 𝔨R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ levelMonomials L R ∧ ∃ m ∈ levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T, ∀ w ∈ s, (c : ℤ) * (ω w + k) ≤ evj m w}) :
    𝔨R = L.extendIdeal R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {f | ∃ a ∈ idealExponents E c T ω k, f = ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)}) := by
  set G' : Set L.FormField := {f | ∃ a ∈ idealExponents E c T ω k, f = ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)} with hG'
  rw [h𝔨]
  unfold FunctionFieldFormOver.extendIdeal Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨hfM, f₀, rfl⟩, m, hm, hU, hcond⟩
    obtain ⟨a, haQ, hUa⟩ := hC' f₀ ((inclusion_mem_monomials_iff L R f₀).1 hfM)
    have hsc := (mem_levelMonoid_natCast_mul_iff τ₂ c a).1 haQ
    have hm₂ := inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials L₂ R hV C he₂ τ₂ hτ₂ _ hsc
    have hpw := inclusion_prod_coordsOfMemRange_zpow_pow L₂ L c hϖ C.e he₂ he a
    have hUa' := isUnitIn_inclusion_of_isUnitIn_restrict L R hUa
    rw [map_div₀] at hUa'
    have hratio : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (m / L₂.incl ((∏ i, levelCoordsOfMemRange L₂ C.e he₂ i ^ (powExponent c a) i : L₂.FormFieldˣ) : L₂.FormField)) := by
      have h1 := isUnitIn_mul_of_isUnitIn_valuedField (isUnitIn_inv_of_isUnitIn hU) (isUnitIn_pow hUa' c)
      have hm0 : m ≠ 0 := hm.1.2.1
      have hf0 : L.incl f₀ ≠ 0 := hfM.2.1
      have : (L.incl f₀ ^ c / m)⁻¹ * (L.incl f₀ / L.incl ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)) ^ c =
          m / L₂.incl ((∏ i, levelCoordsOfMemRange L₂ C.e he₂ i ^ (powExponent c a) i : L₂.FormFieldˣ) : L₂.FormField) := by
        rw [← hpw, div_pow, inv_div]
        field_simp
      rwa [this] at h1
    have hevm : evj m = E (powExponent c a) := by
      rw [← hcc.2.1 _ hsc]
      exact (hev m (levelMonomials_subset_stratum L₂ R hm) _ (levelMonomials_subset_stratum L₂ R hm₂)).2 (isUnitIn_mono (le_stratum g R) hratio)
    have haI : a ∈ idealExponents E c T ω k := fun t ht w hw => by
      have := hcond t ht w hw
      rw [hevm] at this; exact this
    refine Submodule.subset_span ⟨f₀, ?_, rfl⟩
    have : f₀ = (⟨_, hUa.1⟩ : L.restrictSubalgebra R) • ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField) := by
      rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ _ (Units.ne_zero _)]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, haI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haI, rfl⟩ := hx
      have hnn : ∀ v ∈ Vc, 0 ≤ E (powExponent c a) v :=
        nonneg_of_nonneg_on_cells hT (E (powExponent c a)) fun s hs w hw =>
          le_trans (mul_nonneg (Int.natCast_nonneg c) (hk s hs w hw)) (haI s hs w hw)
      have hsc : powExponent c a ∈ levelMonoid τ₂ := (hcc.2.2 _).2 hnn
      have haQ := (mem_levelMonoid_natCast_mul_iff τ₂ c a).2 hsc
      have hm₂ := inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials L₂ R hV C he₂ τ₂ hτ₂ _ hsc
      refine Submodule.subset_span ⟨inclusion_prod_coordsOfMemRange_zpow_mem_formMonomials L R hV C he _ hτ a haQ, _, hm₂, ?_, fun s hs w hw => ?_⟩
      · rw [inclusion_prod_coordsOfMemRange_zpow_pow L₂ L c hϖ C.e he₂ he a, div_self hm₂.1.2.1]
        exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
      · rw [hcc.2.1 _ hsc]; exact haI s hs w hw
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (⟨L.incl a, a.2⟩ : R) hx

theorem restrictSet_eq_span_idealExponents_monomials (hFF : FormOfExtendedSubmoduleEq.{u}) (L₂ L : FunctionFieldForm g K) (c : ℕ) (hϖ : L.ϖ ^ c = L₂.ϖ)
    (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R)) (he₂ : ∀ i, (C.e i : K) ∈ Set.range L₂.incl)
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ₂ : Fin C.m → Fin C.r → ℤ)
    (hτ₂ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ ((c : ℤ) * τ₂ s i))
    (hC' : ∀ f₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal (L.restrictSubalgebra R), ∃ a ∈ levelMonoid (fun s i => (c : ℤ) * τ₂ s i),
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) (f₀ / ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)))
    {r : ℕ} (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (T : Finset (Finset (Fin r → ℤ))) (ω : (Fin r → ℤ) → ℤ) (k : ℕ)
    (evj : K → ((Fin r → ℤ) →+ ℤ)) (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ))
    (hcc : IsCellChart L₂ C.e he₂ τ₂ Vc ℓ evj E) (hT : IsUnimodularTriangulation Vc ℓ c T)
    (hk : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ω w + k)
    (hev : ∀ m ∈ levelMonomials L₂ (stratum g R), ∀ m' ∈ levelMonomials L₂ (stratum g R),
      (evj m = evj m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (stratum g R) (m / m')))
    (𝔨R : Set K)
    (h𝔨 : 𝔨R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ levelMonomials L R ∧ ∃ m ∈ levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T, ∀ w ∈ s, (c : ℤ) * (ω w + k) ≤ evj m w}) :
    L.restrictSet 𝔨R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {f | ∃ a ∈ idealExponents E c T ω k, f = ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)} := by
  have hidem : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {f | ∃ a ∈ idealExponents E c T ω k, f = ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)}) =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) {f | ∃ a ∈ idealExponents E c T ω k, f = ((∏ i, levelCoordsOfMemRange L C.e he i ^ a i : L.FormFieldˣ) : L.FormField)} := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_eq]
  rw [eq_extendIdeal_span_idealExponents_monomials L₂ L c hϖ R hV hP C he₂ he τ₂ hτ₂ hτ hC' Vc ℓ T ω k evj E hcc hT hk hev 𝔨R h𝔨]
  exact hFF kk g K L R (Or.inr ⟨hV, hP⟩) _ hidem
end

end Desingularization.SemistableReduction.LevelIdeals
