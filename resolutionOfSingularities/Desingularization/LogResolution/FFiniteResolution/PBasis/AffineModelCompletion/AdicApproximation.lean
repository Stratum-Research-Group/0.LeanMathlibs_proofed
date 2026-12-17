import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma valuationClosure_subset_valuationClosure {X Y : Set Ω} (h : X ⊆ Y) : valuationClosure w X ⊆ valuationClosure w Y := fun a ha ε hε => by
  obtain ⟨x, hx, h'⟩ := ha ε hε
  exact ⟨x, h hx, h'⟩

lemma subset_valuationClosure (X : Set Ω) : X ⊆ valuationClosure w X := fun a ha ε hε =>
  ⟨a, ha, by rw [sub_self, map_zero]; exact hε⟩

lemma valuation_le_one_of_mem_valuationClosure {X : Set Ω} (hX : ∀ x ∈ X, w x ≤ 1) {a : Ω} (ha : a ∈ valuationClosure w X) : w a ≤ 1 := by
  obtain ⟨x, hx, h⟩ := ha 1 one_pos
  have : a = x + (a - x) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le (hX x hx) h.le)

lemma add_mem_valuationClosure_of_add_mem {X : Set Ω} (hX : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X) {a b : Ω} (ha : a ∈ valuationClosure w X)
    (hb : b ∈ valuationClosure w X) : a + b ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨x, hx, h1⟩ := ha ε hε
  obtain ⟨y, hy, h2⟩ := hb ε hε
  refine ⟨x + y, hX x hx y hy, ?_⟩
  have : a + b - (x + y) = (a - x) + (b - y) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)

lemma mul_mem_valuationClosure_of_mul_mem {X : Set Ω} (hX1 : ∀ x ∈ X, w x ≤ 1) (hX : ∀ x ∈ X, ∀ y ∈ X, x * y ∈ X) {a b : Ω}
    (ha : a ∈ valuationClosure w X) (hb : b ∈ valuationClosure w X) : a * b ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨x, hx, h1⟩ := ha ε hε
  obtain ⟨y, hy, h2⟩ := hb ε hε
  refine ⟨x * y, hX x hx y hy, ?_⟩
  have : a * b - x * y = a * (b - y) + (a - x) * y := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w a * w (b - y) ≤ 1 * w (b - y) := mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_valuationClosure w hX1 ha) (by positivity)
      _ < ε := by rw [one_mul]; exact h2
  · rw [map_mul]
    calc w (a - x) * w y ≤ w (a - x) * 1 := mul_le_mul_of_nonneg_left (hX1 y hy) (by positivity)
      _ < ε := by rw [mul_one]; exact h1

variable {κ : Subfield Ω}

lemma valuation_le_one_of_mem_centerLocalization {B : Subalgebra κ Ω} (hB : ∀ f ∈ B, w f ≤ 1) {f : Ω} (hf : f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) :
    w f ≤ 1 := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf
  rw [map_div₀, hw, div_one]
  exact hB g hg

lemma mem_centerLocalization {B : Subalgebra κ Ω} {f : Ω} (hf : f ∈ B) : f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B :=
  ⟨f, hf, 1, B.one_mem, map_one w, (div_one f).symm⟩

lemma inv_mem_centerLocalization_of_mem {B : Subalgebra κ Ω} {h : Ω} (hh : h ∈ B) (hw : w h = 1) :
    h⁻¹ ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B :=
  ⟨1, B.one_mem, h, hh, hw, (one_div h).symm⟩

lemma mul_mem_centerLocalization {B : Subalgebra κ Ω} {x y : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B)
    (hy : y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : x * y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g1, hg1, h1, hh1, hw1, rfl⟩ := hx
  obtain ⟨g2, hg2, h2, hh2, hw2, rfl⟩ := hy
  exact ⟨g1 * g2, B.mul_mem hg1 hg2, h1 * h2, B.mul_mem hh1 hh2, by rw [map_mul, hw1, hw2, one_mul],
    div_mul_div_comm _ _ _ _⟩

lemma add_mem_centerLocalization {B : Subalgebra κ Ω} {x y : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B)
    (hy : y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : x + y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g1, hg1, h1, hh1, hw1, rfl⟩ := hx
  obtain ⟨g2, hg2, h2, hh2, hw2, rfl⟩ := hy
  have n1 : h1 ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have n2 : h2 ≠ 0 := fun h => by rw [h, map_zero] at hw2; exact zero_ne_one hw2
  exact ⟨g1 * h2 + h1 * g2, B.add_mem (B.mul_mem hg1 hh2) (B.mul_mem hh1 hg2), h1 * h2, B.mul_mem hh1 hh2,
    by rw [map_mul, hw1, hw2, one_mul], div_add_div _ _ n1 n2⟩

lemma centerLocalization_mono {B B' : Subalgebra κ Ω} (h : B ≤ B') : Desingularization.LogResolution.LocalMonomialization.centerLocalization w B ⊆ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B' := by
  rintro f ⟨g, hg, k, hk, hw, rfl⟩
  exact ⟨g, h hg, k, h hk, hw, rfl⟩

end

def ExistsAffineModelAdicApproximation : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      (∀ i, (τ₁ i : Ω) ∈ A₁) → (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ ∈ A₂, 0 < w ζ → w ζ < 1 →
    ∃ A₂' : Subalgebra κ₂ Ω, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂' ∧ A₂ ≤ A₂' ∧
      (∀ a ∈ A₁, ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂', ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂'), a = c + ζ ^ n * d)

lemma exists_eq_mul_inv_add_pow_div_mul {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ₂ : Subfield Ω} (A' : Subalgebra κ₂ Ω)
    (hA1 : ∀ f ∈ A', w f ≤ 1) (ζ a : Ω) (hζ1 : w ζ < 1) (ha0 : a ≠ 0)
    (happ : ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A', ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'), a = c + ζ ^ n * d) :
    ∃ g' ∈ A', ∃ h ∈ A', w h = 1 ∧ ∃ n : ℕ, ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'), g' ≠ 0 ∧
      w (ζ ^ n / g') < 1 ∧ a = g' * (h⁻¹ + ζ ^ n / g' * d) ∧ w (ζ ^ n / g' * d) < 1 := by
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ((Valuation.pos_iff w).2 ha0) hζ1
  obtain ⟨c, ⟨g', hg', h, hh, hw, rfl⟩, d, hd, had⟩ := happ n
  have hd1 : w d ≤ 1 := valuation_le_one_of_mem_valuationClosure w (fun x hx => valuation_le_one_of_mem_centerLocalization w hA1 hx) hd
  have hsmall : w (ζ ^ n * d) < w a := by
    rw [map_mul, map_pow]
    calc w ζ ^ n * w d ≤ w ζ ^ n * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ < w a := by rw [mul_one]; exact hn
  have hc : w (g' / h) = w a := by
    have : g' / h = a - ζ ^ n * d := by rw [had]; ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ hsmall]
  have hg'w : w g' = w a := by rw [map_div₀, hw, div_one] at hc; exact hc
  have hg'0 : g' ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg'w; exact ha0 ((Valuation.zero_iff w).1 hg'w.symm)
  have hh0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
  have he : w (ζ ^ n / g') < 1 := by
    rw [map_div₀, map_pow, hg'w]
    exact (div_lt_one ((Valuation.pos_iff w).2 ha0)).2 hn
  refine ⟨g', hg', h, hh, hw, n, d, hd, hg'0, he, ?_, ?_⟩
  · rw [had]; field_simp
  · rw [map_mul]
    calc w (ζ ^ n / g') * w d ≤ w (ζ ^ n / g') * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ < 1 := by rw [mul_one]; exact he

theorem adicApproxByCenterWithUnitFactors_of_adicApproxByCenter (hAffineModelAdicApprox : ExistsAffineModelAdicApproximation.{u} p) : ExistsAffineModelAdicApproximationWithUnitFactors.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1 Ψ hΨ
  classical
  obtain ⟨A', hA', hle, happ⟩ := hAffineModelAdicApprox Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ
    A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA ζ hζ hζ0 hζ1
  have hA'1 : ∀ f ∈ A', w f ≤ 1 := hA'.2.1
  have hA'L : ∀ f ∈ A', f ∈ L₂ := fun f hf => (hA'.2.2 f).2 ⟨f, hf, 1, A'.one_mem, (div_one f).symm⟩
  have key : ∀ a ∈ Ψ, ∃ g' ∈ A', ∃ h ∈ A', w h = 1 ∧ ∃ n : ℕ, ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'), g' ≠ 0 ∧
      w (ζ ^ n / g') < 1 ∧ a = g' * (h⁻¹ + ζ ^ n / g' * d) ∧ w (ζ ^ n / g' * d) < 1 :=
    fun a ha => exists_eq_mul_inv_add_pow_div_mul w A' hA'1 ζ a hζ1 (hΨ a ha).2 (happ a (hΨ a ha).1)
  choose! G hG H hH hHw Nn Dd hDd hG0 hE ha hEd using key
  let E : Finset Ω := Ψ.image (fun a => ζ ^ Nn a / G a)
  let T : Subalgebra κ₂ Ω :=
    { w.integer with algebraMap_mem' := fun c => hA'1 _ (A'.algebraMap_mem c) }
  have hET : (E : Set Ω) ⊆ T := by
    intro x hx
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (hE a ha').le
  have hEL : ∀ x ∈ (E : Set Ω), x ∈ L₂ := by
    intro x hx
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact L₂.div_mem (_root_.pow_mem (hA'L ζ (hle hζ)) (Nn a)) (hA'L _ (hG a ha'))
  let A'' : Subalgebra κ₂ Ω := A' ⊔ Algebra.adjoin κ₂ (E : Set Ω)
  have hA''1 : ∀ f ∈ A'', w f ≤ 1 := fun f hf =>
    (sup_le (show A' ≤ T from fun x hx => hA'1 x hx) (Algebra.adjoin_le hET) hf : f ∈ T)
  have hA''L : A'' ≤ L₂.toSubalgebra :=
    sup_le (fun x hx => hA'L x hx) (Algebra.adjoin_le fun x hx => hEL x hx)
  have hsub : A' ≤ A'' := le_sup_left
  have hEmem : ∀ a ∈ Ψ, ζ ^ Nn a / G a ∈ A'' := fun a ha' =>
    le_sup_right (α := Subalgebra κ₂ Ω) (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun a => ζ ^ Nn a / G a) ha')))
  have hcl1 : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', w x ≤ 1 := fun x hx => valuation_le_one_of_mem_centerLocalization w hA''1 hx
  have hcladd : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', ∀ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', x + y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'' :=
    fun x hx y hy => add_mem_centerLocalization w hx hy
  have hclmul : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', ∀ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'', x * y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A'' :=
    fun x hx y hy => mul_mem_centerLocalization w hx hy
  refine ⟨A'', ⟨hA'.1.sup (Subalgebra.fg_adjoin_finset E), hA''1, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩,
    hle.trans hsub, fun a ha n => ?_, fun a ha' => ?_⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hA'.2.2 f).1 hf
    exact ⟨g, hsub hg, h, hsub hh, rfl⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := hf
    exact L₂.div_mem (hA''L hg) (hA''L hh)
  · obtain ⟨c, hc', d, hd, rfl⟩ := happ a ha n
    exact ⟨c, centerLocalization_mono w hsub hc', d, valuationClosure_subset_valuationClosure w (centerLocalization_mono w hsub) hd, rfl⟩
  · refine ⟨G a, hsub (hG a ha'), (H a)⁻¹ + ζ ^ Nn a / G a * Dd a, ?_, ?_, ha a ha'⟩
    · refine add_mem_valuationClosure_of_add_mem w hcladd (subset_valuationClosure w _ (inv_mem_centerLocalization_of_mem w (hsub (hH a ha')) (hHw a ha'))) ?_
      exact mul_mem_valuationClosure_of_mul_mem w hcl1 hclmul (subset_valuationClosure w _ (mem_centerLocalization w (hEmem a ha')))
        (valuationClosure_subset_valuationClosure w (centerLocalization_mono w hsub) (hDd a ha'))
    · have h1 : w (H a)⁻¹ = 1 := by rw [map_inv₀, hHw a ha', inv_one]
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hEd a ha'), h1]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma valuation_mul_sub_mul_le {a b c d : Ω} {δ : ℝ≥0} (ha : w a ≤ 1) (hd : w d ≤ 1) (h1 : w (b - d) ≤ δ)
    (h2 : w (a - c) ≤ δ) : w (a * b - c * d) ≤ δ := by
  have : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [this]
  refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · calc w a * w (b - d) ≤ 1 * δ := mul_le_mul' ha h1
      _ = δ := one_mul _
  · calc w (a - c) * w d ≤ δ * 1 := mul_le_mul' h2 hd
      _ = δ := mul_one _

lemma valuation_pow_sub_pow_le {x y : Ω} {δ : ℝ≥0} (hx : w x ≤ 1) (hy : w y ≤ 1) (h : w (x - y) ≤ δ) (n : ℕ) :
    w (x ^ n - y ^ n) ≤ δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_le w (by rw [map_pow]; exact pow_le_one₀ (zero_le) hx) hy h ih

lemma valuation_prod_sub_prod_le {ι : Type} (s : Finset ι) (f g : ι → Ω) {δ : ℝ≥0} (hf : ∀ i, w (f i) ≤ 1)
    (hg : ∀ i, w (g i) ≤ 1) (h : ∀ i, w (f i - g i) ≤ δ) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine valuation_mul_sub_mul_le w (hf a) ?_ ih (h a)
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => (zero_le)) (fun i _ => hg i)

end

def RingHomCloseOfCloseOnPBasis : Prop :=
  ∀ (K Ω : Type u) [CommRing K] [CharP K p] [Field Ω] [CharP Ω p] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → K), IsPBasis p t → ∀ (w : Valuation Ω ℝ≥0) (φ ψ : K →+* Ω) (ρ δ : ℝ≥0), ρ < 1 →
      (∀ g, w (φ g) ≤ 1) → (∀ g, w (ψ g) ≤ 1) → (∀ g, w (φ g - ψ g) ≤ ρ) →
      (∀ i, w (φ (t i) - ψ (t i)) ≤ δ) → ∀ g, w (φ g - ψ g) ≤ δ

theorem ringHomCloseOfCloseOnPBasis : RingHomCloseOfCloseOnPBasis.{u} p := by
  intro K Ω _ _ _ _ ι _ _ t ht w φ ψ ρ δ hρ hφ hψ hclose ht'
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbdd : BddAbove (Set.range fun g => w (φ g - ψ g)) := ⟨ρ, by rintro _ ⟨g, rfl⟩; exact hclose g⟩
  set ε := ⨆ g, w (φ g - ψ g) with hε
  have hle : ∀ g, w (φ g - ψ g) ≤ ε := fun g => le_ciSup hbdd g
  have hερ : ε ≤ ρ := ciSup_le' hclose
  have key : ∀ g, w (φ g - ψ g) ≤ max δ (ε ^ p) := by
    intro g
    obtain ⟨a, ha, -⟩ := ht g
    rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun I _ => ?_
    simp only [map_mul, map_pow, pMonomial, map_prod]
    have e : (∏ i, φ (t i) ^ (I i : ℕ)) * φ (a I) ^ p - (∏ i, ψ (t i) ^ (I i : ℕ)) * ψ (a I) ^ p =
        ((∏ i, φ (t i) ^ (I i : ℕ)) - ∏ i, ψ (t i) ^ (I i : ℕ)) * φ (a I) ^ p +
          (∏ i, ψ (t i) ^ (I i : ℕ)) * (φ (a I) - ψ (a I)) ^ p := by
      rw [sub_pow_char]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]
      calc w ((∏ i, φ (t i) ^ (I i : ℕ)) - ∏ i, ψ (t i) ^ (I i : ℕ)) * w (φ (a I) ^ p) ≤ δ * 1 := by
            refine mul_le_mul' ?_ ?_
            · exact valuation_prod_sub_prod_le w Finset.univ _ _ (fun i => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hφ _))
                (fun i => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hψ _))
                (fun i => valuation_pow_sub_pow_le w (hφ _) (hψ _) (ht' i) _)
            · rw [map_pow]; exact pow_le_one₀ (zero_le) (hφ _)
        _ = δ := mul_one _
    · rw [map_mul, map_pow]
      calc w (∏ i, ψ (t i) ^ (I i : ℕ)) * w (φ (a I) - ψ (a I)) ^ p ≤ 1 * ε ^ p := by
            refine mul_le_mul' ?_ (pow_le_pow_left₀ (zero_le) (hle _) _)
            rw [map_prod]
            exact Finset.prod_le_one₀ (fun _ _ => (zero_le)) (fun i _ => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hψ _))
        _ = ε ^ p := one_mul _
  have hεmax : ε ≤ max δ (ε ^ p) := ciSup_le' key
  have hεδ : ε ≤ δ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ε ≤ ε ^ p := by
      rcases le_max_iff.1 hεmax with h | h
      · exact absurd h (not_le.2 hlt)
      · exact h
    have hpos : 0 < ε := lt_of_le_of_lt (zero_le) hlt
    have hε1 : ε < 1 := lt_of_le_of_lt hερ hρ
    have : ε ^ p < ε := by
      calc ε ^ p ≤ ε ^ 2 := pow_le_pow_of_le_one (zero_le) hε1.le hp2
        _ < ε := by rw [sq]; exact mul_lt_of_lt_one_right hpos hε1
    exact absurd h1 (not_le.2 this)
  exact fun g => (hle g).trans hεδ

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}

def adicApproxSet (B : Subalgebra κ Ω) (ζ : Ω) : Set Ω :=
  {a | ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w B), a = c + ζ ^ n * d}

variable {B : Subalgebra κ Ω}

lemma neg_mem_centerLocalization {x : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) : -x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx
  exact ⟨-g, B.neg_mem hg, h, hh, hw, (neg_div h g).symm⟩

lemma inv_mem_centerLocalization {x : Ω} (hx : x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) (h1 : w x = 1) : x⁻¹ ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx
  rw [map_div₀, hw, div_one] at h1
  exact ⟨h, hh, g, hg, h1, by rw [inv_div]⟩

lemma zero_mem_centerLocalization : (0 : Ω) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  simpa using mem_centerLocalization w (B.zero_mem)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
