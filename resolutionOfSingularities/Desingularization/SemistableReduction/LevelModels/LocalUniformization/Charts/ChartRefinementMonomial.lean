import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.MemIdealSpan
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace ValuationChart
variable {K K' : IntermediateField k Ω} (C : ValuationChart w K) {A A' : Subalgebra (groundValuationRing k w) Ω} {f g : Ω}

theorem exists_isAffineModel_eq_centerSubalgebra : ∃ B, IsAffineModel w K B ∧ C.R = localizationAtCenterSubalgebra w B := by
  obtain ⟨B, hB, h⟩ := C.aff
  exact ⟨B, hB, SetLike.coe_injective (h.trans (coe_centerSubalgebra (w := w) B).symm)⟩

theorem centerSubalgebra_ring : localizationAtCenterSubalgebra w C.R = C.R := by
  obtain ⟨B, -, h⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  rw [h, centerSubalgebra_centerSubalgebra]

theorem valuation_le_one (hf : f ∈ C.R) : w f ≤ 1 := by
  obtain ⟨B, hB, h⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  rw [h] at hf
  exact valuation_le_one_of_mem_centerSubalgebra hB.2.1 f hf

theorem mem_field_of_mem_ring (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, hB, h⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  rw [h] at hf
  exact centerSubalgebra_le_restrictScalars hB.le_restrictScalars hf

theorem inv_mem_of_valuation_eq_one (hf : f ∈ C.R) (h1 : w f = 1) : f⁻¹ ∈ C.R := by
  obtain ⟨B, -, h⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  rw [h] at hf ⊢
  exact inv_mem_centerSubalgebra hf h1

theorem exists_eq_div (hf : f ∈ K) : ∃ g ∈ C.R, ∃ h ∈ C.R, h ≠ 0 ∧ f = g / h := by
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨g, hBR hg, h, hBR hh, h0, rfl⟩

include C in
theorem essFiniteType : Algebra.EssFiniteType k K := by
  obtain ⟨B, hB, -⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  exact hB.essFiniteType

theorem boundaryCoord_ne_zero (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem coord_mem (i : C.CoordinateIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators (hf : f ∈ C.R) (h1 : w f < 1) : MemIdealSpanSupMaximalIdealOfBase C.R C.maxIdealGenerators f := by
  obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, rfl⟩ := C.max_eq f hf h1
  refine ⟨ϖ, a₀, Sum.elim (fun _ => a') (Sum.elim a b), hϖ, ha₀, ?_, ?_⟩
  · rintro (_ | i | j)
    exacts [ha', ha i, hb j]
  · simp [maxIdealGenerators, parameters, Fintype.sum_sum_type, add_assoc]

theorem isMonomial_iff : C.IsMonomial f ↔
    ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = algebraMap k Ω γ * e * laurentMonomial C.x a := Iff.rfl

theorem isMonomial_of_valuation_eq_one (hf : f ∈ C.R) (h1 : w f = 1) : C.IsMonomial f := ⟨1, one_ne_zero, f, hf, h1, 0, by simp⟩

theorem isMonomial_one : C.IsMonomial 1 := C.isMonomial_of_valuation_eq_one C.R.one_mem (map_one w)

theorem isMonomial_algebraMap {γ : k} (hγ : γ ≠ 0) : C.IsMonomial (algebraMap k Ω γ) :=
  ⟨γ, hγ, 1, C.R.one_mem, map_one w, 0, by simp⟩

theorem isMonomial_boundaryCoord (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, one_ne_zero, 1, C.R.one_mem, map_one w, Pi.single i 1, ?_⟩
  rw [map_one, one_mul, one_mul]
  exact (laurentMonomial_single (u := C.x) i).symm

theorem isMonomial_complementCoord : C.IsMonomial C.x0 := by
  refine ⟨C.π, C.pi_ne, 1, C.R.one_mem, map_one w, fun _ => -1, ?_⟩
  have h0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.boundaryCoord_ne_zero i
  rw [mul_one, ← C.prod_eq]
  simp only [zpow_neg, zpow_one, Finset.prod_inv_distrib]
  rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem isMonomial_laurentMonomial (a : Fin C.r → ℤ) : C.IsMonomial (laurentMonomial C.x a) :=
  ⟨1, one_ne_zero, 1, C.R.one_mem, map_one w, a, by rw [map_one, one_mul, one_mul]; rfl⟩

variable {C}

theorem IsMonomial.ne_zero (h : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨γ, hγ, e, -, he, a, rfl⟩ := h
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hγ) e0)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.boundaryCoord_ne_zero i))

theorem IsMonomial.mul (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  obtain ⟨γ', hγ', e', he', he1', b, rfl⟩ := hg
  refine ⟨γ * γ', mul_ne_zero hγ hγ', e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], a + b, ?_⟩
  rw [show (∏ i, C.x i ^ (a + b) i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.boundaryCoord_ne_zero i)], map_mul]
  ring

theorem IsMonomial.inv (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  refine ⟨γ⁻¹, inv_ne_zero hγ, e⁻¹, C.inv_mem_of_valuation_eq_one he he1, by rw [map_inv₀, he1, inv_one], -a, ?_⟩
  rw [map_inv₀, mul_inv, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem IsMonomial.div (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f / g) := by
  rw [div_eq_mul_inv]; exact hf.mul hg.inv

theorem IsMonomial.pow (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact C.isMonomial_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem IsMonomial.zpow (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact hf.pow m
  · rw [zpow_neg, zpow_natCast]; exact (hf.pow m).inv

theorem IsMonomial.prod {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, C.IsMonomial (F a)) :
    C.IsMonomial (∏ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact C.isMonomial_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsMonomial.mem_ring_of_valuation_eq_one (hf : C.IsMonomial f) (h1 : w f = 1) : f ∈ C.R := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  have h1' := h1
  rw [map_mul, map_mul, he1, mul_one, map_prod] at h1'
  simp only [map_zpow₀] at h1'
  have hp : ∏ i, w (C.x i) ^ a i = w (algebraMap k Ω γ⁻¹) := by
    rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right h1'
  have ha : a = 0 := C.valIndep.2 a γ⁻¹ (inv_ne_zero hγ) hp
  subst ha
  have hγ1 : w (algebraMap k Ω γ) = 1 := by simpa [he1] using h1
  simpa using mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C.R hγ1.le) he

theorem IsMonomial.of_valuation_sub_div_lt_one (hf : C.IsMonomial f) (h : (g - f) / f ∈ C.R) (h1 : w ((g - f) / f) < 1) : C.IsMonomial g := by
  have f0 := hf.ne_zero
  have hg : g = (1 + (g - f) / f) * f := by rw [add_mul, div_mul_cancel₀ _ f0]; ring
  have hu : w (1 + (g - f) / f) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  rw [hg]
  exact (C.isMonomial_of_valuation_eq_one (add_mem C.R.one_mem h) hu).mul hf

theorem IsMonomial.of_ring_le {C' : ValuationChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.IsMonomial (C.x i)) (hf : C.IsMonomial f) :
    C'.IsMonomial f := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  exact ((C'.isMonomial_algebraMap hγ).mul (C'.isMonomial_of_valuation_eq_one (hR he) he1)).mul (IsMonomial.prod _ fun i _ => (hx i).zpow _)

theorem IsGroundMaximalIdealMultiple.mem_ring (hf : C.IsGroundMaximalIdealMultiple f) : f ∈ C.R := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := hf
  exact mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C.R hϖ.le) hg

theorem IsGroundMaximalIdealMultiple.mul_left (hg : g ∈ C.R) (hf : C.IsGroundMaximalIdealMultiple f) : C.IsGroundMaximalIdealMultiple (g * f) := by
  obtain ⟨ϖ, hϖ, a, ha, rfl⟩ := hf
  exact ⟨ϖ, hϖ, g * a, mul_mem hg ha, by ring⟩

theorem IsGroundMaximalIdealMultiple.add_algebraMap_mul {ϖ ϖ' : k} {a b : Ω} (hϖ : w (algebraMap k Ω ϖ) < 1) (ha : a ∈ C.R) (hb : b ∈ C.R)
    (h : w (algebraMap k Ω ϖ') ≤ w (algebraMap k Ω ϖ)) :
    C.IsGroundMaximalIdealMultiple (algebraMap k Ω ϖ * a + algebraMap k Ω ϖ' * b) := by
  by_cases h0 : ϖ = 0
  · have h0' : algebraMap k Ω ϖ' = 0 := by
      rw [h0, map_zero, map_zero] at h; exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    exact ⟨ϖ, hϖ, 0, zero_mem _, by simp [h0, h0']⟩
  · have hn : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 h0
    refine ⟨ϖ, hϖ, a + algebraMap k Ω (ϖ' / ϖ) * b, add_mem ha (mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C.R ?_) hb), ?_⟩
    · rw [map_div₀, map_div₀]; exact div_le_one_of_le₀ h (by positivity)
    · have e : algebraMap k Ω ϖ * (algebraMap k Ω ϖ' / algebraMap k Ω ϖ) = algebraMap k Ω ϖ' := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn, mul_one]
      rw [map_div₀, mul_add, ← mul_assoc, e]

theorem IsGroundMaximalIdealMultiple.add (hf : C.IsGroundMaximalIdealMultiple f) (hg : C.IsGroundMaximalIdealMultiple g) : C.IsGroundMaximalIdealMultiple (f + g) := by
  obtain ⟨ϖ, hϖ, a, ha, rfl⟩ := hf
  obtain ⟨ϖ', hϖ', b, hb, rfl⟩ := hg
  rcases le_total (w (algebraMap k Ω ϖ')) (w (algebraMap k Ω ϖ)) with h | h
  · exact IsGroundMaximalIdealMultiple.add_algebraMap_mul hϖ ha hb h
  · rw [add_comm]; exact IsGroundMaximalIdealMultiple.add_algebraMap_mul hϖ' hb ha h

theorem isGroundMaximalIdealMultiple_zero : C.IsGroundMaximalIdealMultiple 0 := ⟨C.π, C.pi_lt, 0, zero_mem _, by simp⟩

theorem IsGroundMaximalIdealMultiple.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, C.IsGroundMaximalIdealMultiple (F a)) :
    C.IsGroundMaximalIdealMultiple (∑ a ∈ s, F a) :=
  Finset.sum_induction F C.IsGroundMaximalIdealMultiple (fun _ _ => IsGroundMaximalIdealMultiple.add) C.isGroundMaximalIdealMultiple_zero h

theorem HasParameters.isMonomial_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasParameters x y) :
    C.IsMonomial f ↔ ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = algebraMap k Ω γ * e * laurentMonomial x a := by
  obtain ⟨hr, hc, hx, -⟩ := h
  subst hr
  have : C.x = x := funext fun i => by rw [hx i]; rfl
  subst this
  exact Iff.rfl

theorem HasMonomialDenominator.of_mem (hf : f ∈ A) : C.HasMonomialDenominator A f := ⟨1, A.one_mem, C.isMonomial_one, by rwa [mul_one]⟩

theorem HasMonomialDenominator.add (hf : C.HasMonomialDenominator A f) (hg : C.HasMonomialDenominator A g) : C.HasMonomialDenominator A (f + g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * b', mul_mem hb hb', hbm.mul hbm', ?_⟩
  have : (f + g) * (b * b') = f * b * b' + g * b' * b := by ring
  rw [this]
  exact add_mem (mul_mem hfb hb') (mul_mem hgb hb)

theorem HasMonomialDenominator.mul (hf : C.HasMonomialDenominator A f) (hg : C.HasMonomialDenominator A g) : C.HasMonomialDenominator A (f * g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * b', mul_mem hb hb', hbm.mul hbm', ?_⟩
  have : f * g * (b * b') = (f * b) * (g * b') := by ring
  rw [this]
  exact mul_mem hfb hgb

theorem HasMonomialDenominator.div (hf : C.HasMonomialDenominator A f) (hg : C.HasMonomialDenominator A g) (hm : C.IsMonomial g) : C.HasMonomialDenominator A (f / g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * (g * b'), mul_mem hb hgb, hbm.mul (hm.mul hbm'), ?_⟩
  have : f / g * (b * (g * b')) = f * b * b' := by
    rw [div_mul_eq_mul_div, div_eq_iff hm.ne_zero]; ring
  rw [this]
  exact mul_mem hfb hb'

theorem exists_subalgebra_mem_iff_hasMonomialDenominator (C : ValuationChart w K) (A : Subalgebra (groundValuationRing k w) Ω) :
    ∃ D : Subalgebra (groundValuationRing k w) Ω, A ≤ D ∧ ∀ f, f ∈ D ↔ C.HasMonomialDenominator A f :=
  ⟨{ carrier := {f | C.HasMonomialDenominator A f}
     mul_mem' := fun ha hb => HasMonomialDenominator.mul ha hb
     add_mem' := fun ha hb => HasMonomialDenominator.add ha hb
     algebraMap_mem' := fun c => HasMonomialDenominator.of_mem (A.algebraMap_mem c) },
   fun _ hf => HasMonomialDenominator.of_mem hf, fun _ => Iff.rfl⟩

theorem HasMonomialDenominator.trans (hA : ∀ g ∈ A', C.HasMonomialDenominator A g) (hf : C.HasMonomialDenominator A' f) : C.HasMonomialDenominator A f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨c, hc, hcm, hfbc⟩ := hA _ hfb
  obtain ⟨d, hd, hdm, hbd⟩ := hA _ hb
  refine ⟨b * d * c, mul_mem hbd hc, (hbm.mul hdm).mul hcm, ?_⟩
  have : f * (b * d * c) = f * b * c * d := by ring
  rw [this]
  exact mul_mem hfbc hd

theorem HasMonomialDenominator.of_ring_le {C' : ValuationChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.IsMonomial (C.x i)) (hA : A ≤ A')
    (hf : C.HasMonomialDenominator A f) : C'.HasMonomialDenominator A' f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  exact ⟨b, hA hb, hbm.of_ring_le hR hx, hA hfb⟩

theorem HasMonomialDenominatorsOver.mono (h : C.HasMonomialDenominatorsOver A) (h1 : A ≤ A') (h2 : A' ≤ C.R) : C.HasMonomialDenominatorsOver A' :=
  ⟨h2, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := h.2 f hf
    exact ⟨b, h1 hb, hbm, h1 hfb⟩⟩

theorem HasMonomialDenominatorsOver.of_hasMonomialDenominator (h : C.HasMonomialDenominatorsOver A') (h1 : A ≤ C.R) (h2 : ∀ g ∈ A', C.HasMonomialDenominator A g) : C.HasMonomialDenominatorsOver A :=
  ⟨h1, fun f hf => HasMonomialDenominator.trans h2 (h.2 f hf)⟩

theorem hasMonomialDenominatorsOver_of_eq_centerSubalgebra {B : Subalgebra (groundValuationRing k w) Ω} (hB : C.R = localizationAtCenterSubalgebra w B) (h1 : A ≤ C.R)
    (h2 : ∀ g ∈ B, C.HasMonomialDenominator A g) : C.HasMonomialDenominatorsOver A := by
  refine ⟨h1, fun f hf => ?_⟩
  have hBR : B ≤ C.R := by rw [hB]; exact le_centerSubalgebra B
  rw [hB] at hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
  exact HasMonomialDenominator.div (h2 g hg) (h2 h hh) (C.isMonomial_of_valuation_eq_one (hBR hh) hh1)

theorem IsRefinedBy.refl (C : ValuationChart w K) : C.IsRefinedBy C := ⟨⟨le_rfl, fun _ hf => HasMonomialDenominator.of_mem hf⟩, C.isMonomial_boundaryCoord⟩

theorem IsRefinedBy.ring_le {C' : ValuationChart w K} (h : C.IsRefinedBy C') : C.R ≤ C'.R := h.1.1

theorem IsRefinedBy.isMonomial {C' : ValuationChart w K} (h : C.IsRefinedBy C') (hf : C.IsMonomial f) : C'.IsMonomial f := hf.of_ring_le h.1.1 h.2

theorem IsRefinedBy.trans {C' C'' : ValuationChart w K} (h : C.IsRefinedBy C') (h' : C'.IsRefinedBy C'') : C.IsRefinedBy C'' :=
  ⟨HasMonomialDenominatorsOver.of_hasMonomialDenominator h'.1 (h.ring_le.trans h'.ring_le) fun g hg => HasMonomialDenominator.of_ring_le h'.ring_le h'.2 le_rfl (h.1.2 g hg),
   fun i => h'.isMonomial (h.2 i)⟩

theorem HasMonomialDenominatorsOver.trans_isRefinedBy {C' : ValuationChart w K} (h : C.HasMonomialDenominatorsOver A) (h' : C.IsRefinedBy C') : C'.HasMonomialDenominatorsOver A :=
  HasMonomialDenominatorsOver.of_hasMonomialDenominator h'.1 (h.1.trans h'.ring_le) fun g hg => HasMonomialDenominator.of_ring_le h'.ring_le h'.2 le_rfl (h.2 g hg)

end ValuationChart

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
