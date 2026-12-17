import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelLogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.IdealOperationsDefinedOver
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def IsCellChart (L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r₀ m r : ℕ} (e : Fin r₀ → Kˣ) (he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl)
    (τ₂ : Fin m → Fin r₀ → ℤ) (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (evj : K → ((Fin r → ℤ) →+ ℤ))
    (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) : Prop :=
  E (Pi.single (Fin.last r₀) 1) = ℓ ∧
  (∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, evj (L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ e he₂ i ^ b i : L₂.formFieldˣ) : L₂.formField)) = E b) ∧
  (∀ b, b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ ↔ ∀ v ∈ Vc, 0 ≤ E b v)

theorem levelCoordinates_prod_zpow_add (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (a b : Fin (r + 1) → ℤ) :
    ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ (a + b) i : L.formFieldˣ) : L.formField) =
      ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ a i : L.formFieldˣ) : L.formField) * ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ b i : L.formFieldˣ) : L.formField) := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem levelCoordinates_prod_zpow_single_last (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (n : ℕ) :
    ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ (n • (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ)) i : L.formFieldˣ) : L.formField) = L.formUniformizer ^ n := by
  classical
  rw [Finset.prod_eq_single (Fin.last r)]
  · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_last]
  · intro i _ hi; simp [Pi.single_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem levelCoordinates_prod_zpow_mem_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (C.r + 1) → ℤ) (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) :
    ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField) ∈ L.comapSubalgebra R := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using (L.comapSubalgebra R).one_mem
  · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L R hV C he τ hτ a ha ha0).1

theorem embedding_prod_zpow_mem_monomials (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {πR : Set K}
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ : Fin C.m → Fin C.r → ℤ)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i) (a : Fin (C.r + 1) → ℤ) (ha : a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) :
    L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R := by
  refine ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L R _).2 ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_mem_comapSubalgebra L R hV C he τ hτ a ha, Units.ne_zero _, fun z hz => ?_⟩, ⟨_, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul (L.comapSubalgebra R) _ _).1 hz
  have hp : L.formUniformizer ∈ L.comapSubalgebra R := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_mem_comapSubalgebra L R hV C he τ hτ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_last_mem_levelMonoid τ)
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last L C.e he 1
    rw [one_smul, pow_one] at h1
    rwa [h1] at this
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_single_last_sub_mem_levelMonoid τ a
  refine ⟨(L.comapSubalgebra R).mul_mem hy hp, n, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul (L.comapSubalgebra R) _ _).2
    ⟨y ^ n * ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ (n • (Pi.single (Fin.last C.r) (1 : ℤ) : Fin (C.r + 1) → ℤ) - a) i : L.formFieldˣ) : L.formField),
      (L.comapSubalgebra R).mul_mem ((L.comapSubalgebra R).pow_mem hy n) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_mem_comapSubalgebra L R hV C he τ hτ _ hn), ?_⟩⟩
  rw [mul_pow, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last L C.e he n, mul_assoc, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_add]
  congr 4; funext i; simp

theorem isUnitIn_mono {R S : Subalgebra g.vE.integer K} (h : R ≤ S) {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_mul {R : Subalgebra g.vE.integer K} {x y : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) (hy : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv_of_isUnitIn {R : Subalgebra g.vE.integer K} {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_pow {R : Subalgebra g.vE.integer K} {x : K} (hx : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) (n : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 n⟩

theorem eq_spanImage_spanIn_idealExponents (L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : ℕ) (hϖ : L.ϖ ^ c = L₂.ϖ)
    (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (he₂ : ∀ i, (C.e i : K) ∈ Set.range L₂.incl)
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ₂ : Fin C.m → Fin C.r → ℤ)
    (hτ₂ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ ((c : ℤ) * τ₂ s i))
    (hC' : ∀ f₀ ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R), ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s i => (c : ℤ) * τ₂ s i),
      Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) (f₀ / ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)))
    {r : ℕ} (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (T : Finset (Finset (Fin r → ℤ))) (ω : (Fin r → ℤ) → ℤ) (k : ℕ)
    (evj : K → ((Fin r → ℤ) →+ ℤ)) (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ))
    (hcc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart L₂ C.e he₂ τ₂ Vc ℓ evj E) (hT : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation Vc ℓ c T)
    (hk : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ω w + k)
    (hev : ∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∀ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R),
      (evj m = evj m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (m / m')))
    (𝔨R : Set K)
    (h𝔨 : 𝔨R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R ∧ ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T, ∀ w ∈ s, (c : ℤ) * (ω w + k) ≤ evj m w}) :
    𝔨R = L.spanImage R (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k, f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)}) := by
  set G' : Set L.formField := {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k, f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} with hG'
  rw [h𝔨]
  unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.spanImage Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨hfM, f₀, rfl⟩, m, hm, hU, hcond⟩
    obtain ⟨a, haQ, hUa⟩ := hC' f₀ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L R f₀).1 hfM)
    have hsc := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c a).1 haQ
    have hm₂ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials L₂ R hV C he₂ τ₂ hτ₂ _ hsc
    have hpw := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_prod_zpow_pow L₂ L c hϖ C.e he₂ he a
    have hUa' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L R hUa
    rw [map_div₀] at hUa'
    have hratio : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (m / L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ C.e he₂ i ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a) i : L₂.formFieldˣ) : L₂.formField)) := by
      have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_inv_of_isUnitIn hU) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_pow hUa' c)
      have hm0 : m ≠ 0 := hm.1.2.1
      have hf0 : L.incl f₀ ≠ 0 := hfM.2.1
      have : (L.incl f₀ ^ c / m)⁻¹ * (L.incl f₀ / L.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)) ^ c =
          m / L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ C.e he₂ i ^ (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a) i : L₂.formFieldˣ) : L₂.formField) := by
        rw [← hpw, div_pow, inv_div]
        field_simp
      rwa [this] at h1
    have hevm : evj m = E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a) := by
      rw [← hcc.2.1 _ hsc]
      exact (hev m (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum L₂ R hm) _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum L₂ R hm₂)).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mono (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_stratum g R) hratio)
    have haI : a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k := fun t ht w hw => by
      have := hcond t ht w hw
      rw [hevm] at this; exact this
    refine Submodule.subset_span ⟨f₀, ?_, rfl⟩
    have : f₀ = (⟨_, hUa.1⟩ : L.comapSubalgebra R) • ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField) := by
      rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ _ (Units.ne_zero _)]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, haI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haI, rfl⟩ := hx
      have hnn : ∀ v ∈ Vc, 0 ≤ E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a) v :=
        Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.nonneg_of_nonneg_on_cells hT (E (Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a)) fun s hs w hw =>
          le_trans (mul_nonneg (Int.natCast_nonneg c) (hk s hs w hw)) (haI s hs w hw)
      have hsc : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.powExponent c a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ := (hcc.2.2 _).2 hnn
      have haQ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_natCast_mul_iff τ₂ c a).2 hsc
      have hm₂ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials L₂ R hV C he₂ τ₂ hτ₂ _ hsc
      refine Submodule.subset_span ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials L R hV C he _ hτ a haQ, _, hm₂, ?_, fun s hs w hw => ?_⟩
      · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_levelCoordinates_prod_zpow_pow L₂ L c hϖ C.e he₂ he a, div_self hm₂.1.2.1]
        exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
      · rw [hcc.2.1 _ hsc]; exact haI s hs w hw
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (⟨L.incl a, a.2⟩ : R) hx

theorem comapSet_eq_spanIn_idealExponents (hFF : Desingularization.SemistableReduction.LevelSubrings.FaithfullyFlatOverForm.{u}) (L₂ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : ℕ) (hϖ : L.ϖ ^ c = L₂.ϖ)
    (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R)) (he₂ : ∀ i, (C.e i : K) ∈ Set.range L₂.incl)
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (τ₂ : Fin C.m → Fin C.r → ℤ)
    (hτ₂ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i)
    (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ ((c : ℤ) * τ₂ s i))
    (hC' : ∀ f₀ ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R), ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid (fun s i => (c : ℤ) * τ₂ s i),
      Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) (f₀ / ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)))
    {r : ℕ} (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (T : Finset (Finset (Fin r → ℤ))) (ω : (Fin r → ℤ) → ℤ) (k : ℕ)
    (evj : K → ((Fin r → ℤ) →+ ℤ)) (E : (Fin (C.r + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ))
    (hcc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart L₂ C.e he₂ τ₂ Vc ℓ evj E) (hT : Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsUnimodularTriangulation Vc ℓ c T)
    (hk : ∀ s ∈ T, ∀ w ∈ s, 0 ≤ ω w + k)
    (hev : ∀ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∀ m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R),
      (evj m = evj m' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (m / m')))
    (𝔨R : Set K)
    (h𝔨 : 𝔨R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f | f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R ∧ ∃ m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ R, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (f ^ c / m) ∧
      ∀ s ∈ T, ∀ w ∈ s, (c : ℤ) * (ω w + k) ≤ evj m w}) :
    L.comapSet 𝔨R = Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k, f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} := by
  have hidem : Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k, f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)}) =
      Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) {f | ∃ a ∈ Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.idealExponents E c T ω k, f = ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he i ^ a i : L.formFieldˣ) : L.formField)} := by
    unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_spanImage_spanIn_idealExponents L₂ L c hϖ R hV hP C he₂ he τ₂ hτ₂ hτ hC' Vc ℓ T ω k evj E hcc hT hk hev 𝔨R h𝔨]
  exact hFF kk g K L R (Or.inr ⟨hV, hP⟩) _ hidem
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
