import Desingularization.SemistableReduction.ValuedFields.Charts.ValuationCenter
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.InitialIdeals.CloseToIdeal
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace MonomialChart
variable {K K' : IntermediateField k Ω} (C : MonomialChart w K) {A A' : Subalgebra (valuationRing k w) Ω} {f g : Ω}

theorem exists_isAffine : ∃ B, IsAffine w K B ∧ C.R = center w B := by
  obtain ⟨B, hB, h⟩ := C.aff
  exact ⟨B, hB, SetLike.coe_injective (h.trans (coe_center (w := w) B).symm)⟩

theorem center_baseRing : center w C.R = C.R := by
  obtain ⟨B, -, h⟩ := C.exists_isAffine
  rw [h, center_center]

theorem le_one (hf : f ∈ C.R) : w f ≤ 1 := by
  obtain ⟨B, hB, h⟩ := C.exists_isAffine
  rw [h] at hf
  exact center_le_one hB.2.1 f hf

theorem mem_field (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, hB, h⟩ := C.exists_isAffine
  rw [h] at hf
  exact center_le_field hB.le hf

theorem inv_mem (hf : f ∈ C.R) (h1 : w f = 1) : f⁻¹ ∈ C.R := by
  obtain ⟨B, -, h⟩ := C.exists_isAffine
  rw [h] at hf ⊢
  exact inv_mem_center hf h1

theorem exists_div (hf : f ∈ K) : ∃ g ∈ C.R, ∃ h ∈ C.R, h ≠ 0 ∧ f = g / h := by
  obtain ⟨B, hB, hR⟩ := C.exists_isAffine
  have hBR : B ≤ C.R := by rw [hR]; exact le_center B
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨g, hBR hg, h, hBR hh, h0, rfl⟩

include C in
theorem essFiniteType : Algebra.EssFiniteType k K := by
  obtain ⟨B, hB, -⟩ := C.exists_isAffine
  exact hB.essFiniteType

theorem x_ne_zero (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem t_mem (i : C.Index) : C.parameter i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem xy_mem_ideal (hf : f ∈ C.R) (h1 : w f < 1) : initialIdealCenter C.R C.baseCoordinatesXY f := by
  obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, rfl⟩ := C.max_eq f hf h1
  refine ⟨ϖ, a₀, Sum.elim (fun _ => a') (Sum.elim a b), hϖ, ha₀, ?_, ?_⟩
  · rintro (_ | i | j)
    exacts [ha', ha i, hb j]
  · simp [baseCoordinatesXY, coordinatesXY, Fintype.sum_sum_type, add_assoc]

theorem isMonomial_unit (hf : f ∈ C.R) (h1 : w f = 1) : C.monomial f := ⟨1, one_ne_zero, f, hf, h1, 0, by simp⟩

theorem isMonomial_one : C.monomial 1 := C.isMonomial_unit C.R.one_mem (map_one w)

theorem isMonomial_const {γ : k} (hγ : γ ≠ 0) : C.monomial (algebraMap k Ω γ) :=
  ⟨γ, hγ, 1, C.R.one_mem, map_one w, 0, by simp⟩

theorem isMonomial_x (i : Fin C.r) : C.monomial (C.x i) := by
  refine ⟨1, one_ne_zero, 1, C.R.one_mem, map_one w, Pi.single i 1, ?_⟩
  rw [map_one, one_mul, one_mul]
  exact (monomial_single (u := C.x) i).symm

theorem isMonomial_monomial (a : Fin C.r → ℤ) : C.monomial (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial C.x a) :=
  ⟨1, one_ne_zero, 1, C.R.one_mem, map_one w, a, by rw [map_one, one_mul, one_mul]; rfl⟩

variable {C}

theorem monomial.ne_zero (h : C.monomial f) : f ≠ 0 := by
  obtain ⟨γ, hγ, e, -, he, a, rfl⟩ := h
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hγ) e0)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne_zero i))

theorem monomial.mul (hf : C.monomial f) (hg : C.monomial g) : C.monomial (f * g) := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  obtain ⟨γ', hγ', e', he', he1', b, rfl⟩ := hg
  refine ⟨γ * γ', mul_ne_zero hγ hγ', e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], a + b, ?_⟩
  rw [show (∏ i, C.x i ^ (a + b) i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.x_ne_zero i)], map_mul]
  ring

theorem monomial.inv (hf : C.monomial f) : C.monomial f⁻¹ := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  refine ⟨γ⁻¹, inv_ne_zero hγ, e⁻¹, C.inv_mem he he1, by rw [map_inv₀, he1, inv_one], -a, ?_⟩
  rw [map_inv₀, mul_inv, mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem monomial.div (hf : C.monomial f) (hg : C.monomial g) : C.monomial (f / g) := by
  rw [div_eq_mul_inv]; exact hf.mul hg.inv

theorem monomial.pow (hf : C.monomial f) (n : ℕ) : C.monomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact C.isMonomial_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem monomial.zpow (hf : C.monomial f) (n : ℤ) : C.monomial (f ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact hf.pow m
  · rw [zpow_neg, zpow_natCast]; exact (hf.pow m).inv

theorem monomial.prod {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, C.monomial (F a)) :
    C.monomial (∏ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact C.isMonomial_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem monomial.mem_of_eq_one (hf : C.monomial f) (h1 : w f = 1) : f ∈ C.R := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  have h1' := h1
  rw [map_mul, map_mul, he1, mul_one, map_prod] at h1'
  simp only [map_zpow₀] at h1'
  have hp : ∏ i, w (C.x i) ^ a i = w (algebraMap k Ω γ⁻¹) := by
    rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right h1'
  have ha : a = 0 := C.valIndep.2 a γ⁻¹ (inv_ne_zero hγ) hp
  subst ha
  have hγ1 : w (algebraMap k Ω γ) = 1 := by simpa [he1] using h1
  simpa using mul_mem (ValuationSubringAdjoin.algebraMap_mem_of_le C.R hγ1.le) he

theorem monomial.of_close (hf : C.monomial f) (h : (g - f) / f ∈ C.R) (h1 : w ((g - f) / f) < 1) : C.monomial g := by
  have f0 := hf.ne_zero
  have hg : g = (1 + (g - f) / f) * f := by rw [add_mul, div_mul_cancel₀ _ f0]; ring
  have hu : w (1 + (g - f) / f) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  rw [hg]
  exact (C.isMonomial_unit (add_mem C.R.one_mem h) hu).mul hf

theorem monomial.of_le {C' : MonomialChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.monomial (C.x i)) (hf : C.monomial f) :
    C'.monomial f := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  exact ((C'.isMonomial_const hγ).mul (C'.isMonomial_unit (hR he) he1)).mul (monomial.prod _ fun i _ => (hx i).zpow _)

theorem IsContainedInFull.mem (hf : C.IsContainedInFull f) : f ∈ C.R := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := hf
  exact mul_mem (ValuationSubringAdjoin.algebraMap_mem_of_le C.R hϖ.le) hg

theorem IsContainedInFull.mul_left (hg : g ∈ C.R) (hf : C.IsContainedInFull f) : C.IsContainedInFull (g * f) := by
  obtain ⟨ϖ, hϖ, a, ha, rfl⟩ := hf
  exact ⟨ϖ, hϖ, g * a, mul_mem hg ha, by ring⟩

theorem IsContainedInFull.add_of_mem {ϖ ϖ' : k} {a b : Ω} (hϖ : w (algebraMap k Ω ϖ) < 1) (ha : a ∈ C.R) (hb : b ∈ C.R)
    (h : w (algebraMap k Ω ϖ') ≤ w (algebraMap k Ω ϖ)) :
    C.IsContainedInFull (algebraMap k Ω ϖ * a + algebraMap k Ω ϖ' * b) := by
  by_cases h0 : ϖ = 0
  · have h0' : algebraMap k Ω ϖ' = 0 := by
      rw [h0, map_zero, map_zero] at h; exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    exact ⟨ϖ, hϖ, 0, zero_mem _, by simp [h0, h0']⟩
  · have hn : algebraMap k Ω ϖ ≠ 0 := (_root_.map_ne_zero _).2 h0
    refine ⟨ϖ, hϖ, a + algebraMap k Ω (ϖ' / ϖ) * b, add_mem ha (mul_mem (ValuationSubringAdjoin.algebraMap_mem_of_le C.R ?_) hb), ?_⟩
    · rw [map_div₀, map_div₀]; exact div_le_one_of_le₀ h (by positivity)
    · have e : algebraMap k Ω ϖ * (algebraMap k Ω ϖ' / algebraMap k Ω ϖ) = algebraMap k Ω ϖ' := by
        rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn, mul_one]
      rw [map_div₀, mul_add, ← mul_assoc, e]

theorem IsContainedInFull.add (hf : C.IsContainedInFull f) (hg : C.IsContainedInFull g) : C.IsContainedInFull (f + g) := by
  obtain ⟨ϖ, hϖ, a, ha, rfl⟩ := hf
  obtain ⟨ϖ', hϖ', b, hb, rfl⟩ := hg
  rcases le_total (w (algebraMap k Ω ϖ')) (w (algebraMap k Ω ϖ)) with h | h
  · exact IsContainedInFull.add_of_mem hϖ ha hb h
  · rw [add_comm]; exact IsContainedInFull.add_of_mem hϖ' hb ha h

theorem zero_mem_fullIdeal : C.IsContainedInFull 0 := ⟨C.π, C.pi_lt, 0, zero_mem _, by simp⟩

theorem IsContainedInFull.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, C.IsContainedInFull (F a)) :
    C.IsContainedInFull (∑ a ∈ s, F a) :=
  Finset.sum_induction F C.IsContainedInFull (fun _ _ => IsContainedInFull.add) C.zero_mem_fullIdeal h

theorem HasCoordinatesXY.isMonomial_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasCoordinatesXY x y) :
    C.monomial f ↔ ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = algebraMap k Ω γ * e * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a := by
  obtain ⟨hr, hc, hx, -⟩ := h
  subst hr
  have : C.x = x := funext fun i => by rw [hx i]; rfl
  subst this
  exact Iff.rfl

theorem HasCoordinatesXY.range_x {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasCoordinatesXY x y) :
    Set.range C.x = Set.range x ∧ Set.range C.y = Set.range y := by
  obtain ⟨hr, hc, hx, hy⟩ := h
  subst hr hc
  have h1 : C.x = x := funext fun i => by rw [hx i]; rfl
  have h2 : C.y = y := funext fun i => by rw [hy i]; rfl
  rw [h1, h2]
  exact ⟨rfl, rfl⟩

theorem HasDenominatorsIn.of_mem (hf : f ∈ A) : C.HasDenominatorsIn A f := ⟨1, A.one_mem, C.isMonomial_one, by rwa [mul_one]⟩

theorem HasDenominatorsIn.add (hf : C.HasDenominatorsIn A f) (hg : C.HasDenominatorsIn A g) : C.HasDenominatorsIn A (f + g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * b', mul_mem hb hb', hbm.mul hbm', ?_⟩
  have : (f + g) * (b * b') = f * b * b' + g * b' * b := by ring
  rw [this]
  exact add_mem (mul_mem hfb hb') (mul_mem hgb hb)

theorem HasDenominatorsIn.mul (hf : C.HasDenominatorsIn A f) (hg : C.HasDenominatorsIn A g) : C.HasDenominatorsIn A (f * g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * b', mul_mem hb hb', hbm.mul hbm', ?_⟩
  have : f * g * (b * b') = (f * b) * (g * b') := by ring
  rw [this]
  exact mul_mem hfb hgb

theorem HasDenominatorsIn.div (hf : C.HasDenominatorsIn A f) (hg : C.HasDenominatorsIn A g) (hm : C.monomial g) : C.HasDenominatorsIn A (f / g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * (g * b'), mul_mem hb hgb, hbm.mul (hm.mul hbm'), ?_⟩
  have : f / g * (b * (g * b')) = f * b * b' := by
    rw [div_mul_eq_mul_div, div_eq_iff hm.ne_zero]; ring
  rw [this]
  exact mul_mem hfb hb'

theorem exists_denominatorAlgebra (C : MonomialChart w K) (A : Subalgebra (valuationRing k w) Ω) :
    ∃ D : Subalgebra (valuationRing k w) Ω, A ≤ D ∧ ∀ f, f ∈ D ↔ C.HasDenominatorsIn A f :=
  ⟨{ carrier := {f | C.HasDenominatorsIn A f}
     mul_mem' := fun ha hb => HasDenominatorsIn.mul ha hb
     add_mem' := fun ha hb => HasDenominatorsIn.add ha hb
     algebraMap_mem' := fun c => HasDenominatorsIn.of_mem (A.algebraMap_mem c) },
   fun _ hf => HasDenominatorsIn.of_mem hf, fun _ => Iff.rfl⟩

theorem HasDenominatorsIn.trans (hA : ∀ g ∈ A', C.HasDenominatorsIn A g) (hf : C.HasDenominatorsIn A' f) : C.HasDenominatorsIn A f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨c, hc, hcm, hfbc⟩ := hA _ hfb
  obtain ⟨d, hd, hdm, hbd⟩ := hA _ hb
  refine ⟨b * d * c, mul_mem hbd hc, (hbm.mul hdm).mul hcm, ?_⟩
  have : f * (b * d * c) = f * b * c * d := by ring
  rw [this]
  exact mul_mem hfbc hd

theorem HasDenominatorsIn.of_le {C' : MonomialChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.monomial (C.x i)) (hA : A ≤ A')
    (hf : C.HasDenominatorsIn A f) : C'.HasDenominatorsIn A' f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  exact ⟨b, hA hb, hbm.of_le hR hx, hA hfb⟩

theorem HasDenominatorsOver.mono (h : C.HasDenominatorsOver A) (h1 : A ≤ A') (h2 : A' ≤ C.R) : C.HasDenominatorsOver A' :=
  ⟨h2, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := h.2 f hf
    exact ⟨b, h1 hb, hbm, h1 hfb⟩⟩

theorem HasDenominatorsOver.of_hasDenominatorIn (h : C.HasDenominatorsOver A') (h1 : A ≤ C.R) (h2 : ∀ g ∈ A', C.HasDenominatorsIn A g) : C.HasDenominatorsOver A :=
  ⟨h1, fun f hf => HasDenominatorsIn.trans h2 (h.2 f hf)⟩

theorem hasDenominatorOver_of_mem_center {B : Subalgebra (valuationRing k w) Ω} (hB : C.R = center w B) (h1 : A ≤ C.R)
    (h2 : ∀ g ∈ B, C.HasDenominatorsIn A g) : C.HasDenominatorsOver A := by
  refine ⟨h1, fun f hf => ?_⟩
  have hBR : B ≤ C.R := by rw [hB]; exact le_center B
  rw [hB] at hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_center.1 hf
  exact HasDenominatorsIn.div (h2 g hg) (h2 h hh) (C.isMonomial_unit (hBR hh) hh1)

theorem Dominates.refl (C : MonomialChart w K) : C.Dominates C := ⟨⟨le_rfl, fun _ hf => HasDenominatorsIn.of_mem hf⟩, C.isMonomial_x⟩

theorem Dominates.le {C' : MonomialChart w K} (h : C.Dominates C') : C.R ≤ C'.R := h.1.1

theorem Dominates.mono {C' : MonomialChart w K} (h : C.Dominates C') (hf : C.monomial f) : C'.monomial f := hf.of_le h.1.1 h.2

theorem Dominates.trans {C' C'' : MonomialChart w K} (h : C.Dominates C') (h' : C'.Dominates C'') : C.Dominates C'' :=
  ⟨HasDenominatorsOver.of_hasDenominatorIn h'.1 (h.le.trans h'.le) fun g hg => HasDenominatorsIn.of_le h'.le h'.2 le_rfl (h.1.2 g hg),
   fun i => h'.mono (h.2 i)⟩

theorem HasDenominatorsOver.trans_le {C' : MonomialChart w K} (h : C.HasDenominatorsOver A) (h' : C.Dominates C') : C'.HasDenominatorsOver A :=
  HasDenominatorsOver.of_hasDenominatorIn h'.1 (h.1.trans h'.le) fun g hg => HasDenominatorsIn.of_le h'.le h'.2 le_rfl (h.2 g hg)

end MonomialChart

end Desingularization.SemistableReduction.RegularModels.LocalUniformization
