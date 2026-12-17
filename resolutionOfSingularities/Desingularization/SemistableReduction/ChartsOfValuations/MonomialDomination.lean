import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace MonomialChart
variable {K K' : IntermediateField k Ω} (C : MonomialChart w K) {A A' : Subalgebra k Ω} {f g : Ω}

theorem exists_isAffineModel_localRing_eq : ∃ B, IsAffineModel w K B ∧ C.R = localizationAtCenterSubalgebra w B := by
  obtain ⟨B, hB, h⟩ := C.aff
  exact ⟨B, hB, SetLike.coe_injective (h.trans (coe_localizationAtCenterSubalgebra (w := w) B).symm)⟩
theorem localizationAtCenterSubalgebra_localRing : localizationAtCenterSubalgebra w C.R = C.R := by
  obtain ⟨B, -, h⟩ := C.exists_isAffineModel_localRing_eq
  rw [h, localizationAtCenterSubalgebra_idem]
theorem valuation_le_one (hf : f ∈ C.R) : w f ≤ 1 := by
  obtain ⟨B, hB, h⟩ := C.exists_isAffineModel_localRing_eq
  rw [h] at hf
  exact valuation_le_one_of_mem_localizationAtCenterSubalgebra hB.2.1 f hf
theorem mem_field_of_mem_localRing (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, hB, h⟩ := C.exists_isAffineModel_localRing_eq
  rw [h] at hf
  exact localizationAtCenterSubalgebra_le_intermediateField hB.le_toSubalgebra hf
theorem inv_mem (hf : f ∈ C.R) (h1 : w f = 1) : f⁻¹ ∈ C.R := by
  obtain ⟨B, -, h⟩ := C.exists_isAffineModel_localRing_eq
  rw [h] at hf ⊢
  exact inv_mem_localizationAtCenterSubalgebra hf h1
theorem exists_eq_div (hf : f ∈ K) : ∃ g ∈ C.R, ∃ h ∈ C.R, h ≠ 0 ∧ f = g / h := by
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_localRing_eq
  have hBR : B ≤ C.R := by rw [hR]; exact le_localizationAtCenterSubalgebra B
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨g, hBR hg, h, hBR hh, h0, rfl⟩
include C in
theorem essFiniteType : Algebra.EssFiniteType k K := by
  obtain ⟨B, hB, -⟩ := C.exists_isAffineModel_localRing_eq
  exact hB.essFiniteType
theorem isNoetherianRing_localRing : IsNoetherianRing C.R := by
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_localRing_eq
  have hBR : B ≤ C.R := by rw [hR]; exact le_localizationAtCenterSubalgebra B
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB.1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  letI : Algebra B C.R := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  let M : Submonoid B :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M C.R := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : B) : Ω) = 1 := y.2
      have h0 : ((y : B) : Ω) ≠ 0 := by intro h; rw [h] at hy; simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, C.inv_mem (hBR (y : B).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · have hz : (z : Ω) ∈ localizationAtCenterSubalgebra w B := by rw [← hR]; exact z.2
      obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_localizationAtCenterSubalgebra.1 hz
      have h0 : h ≠ 0 := by intro h'; rw [h'] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B C.R x : C.R) : Ω) = algebraMap B C.R y := congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  exact IsLocalization.isNoetherianRing M C.R inferInstance
theorem monomialCoordinates_ne_zero (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i
theorem coordinates_mem (i : C.CoordinateIndex) : C.coordinates i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i
theorem params_mem_and_valuation_lt_one (i : Fin C.r ⊕ Fin C.c) : C.params i ∈ C.R ∧ w (C.params i) < 1 := by
  rcases i with i | i
  · exact C.x_mem i
  · exact C.y_mem i
theorem memIdealSpan_params (hf : f ∈ C.R) (h1 : w f < 1) : MemIdealSpan C.R C.params f := by
  show MemIdealSpan C.R (Sum.elim C.x C.y) f
  exact memIdealSpan_sum_elim_iff.2 (C.max_eq f hf h1)
theorem isMonomial_iff : C.IsMonomial f ↔ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = e * laurentMonomial C.x a := Iff.rfl
theorem isMonomial_of_valuation_eq_one (hf : f ∈ C.R) (h1 : w f = 1) : C.IsMonomial f := ⟨f, hf, h1, 0, by simp⟩
theorem isMonomial_one : C.IsMonomial 1 := C.isMonomial_of_valuation_eq_one C.R.one_mem (map_one w)
theorem isMonomial_monomialCoordinates (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, C.R.one_mem, map_one w, Pi.single i 1, ?_⟩
  rw [one_mul]
  exact (laurentMonomial_single (u := C.x) i).symm
theorem isMonomial_laurentMonomial (a : Fin C.r → ℤ) : C.IsMonomial (laurentMonomial C.x a) :=
  ⟨1, C.R.one_mem, map_one w, a, by rw [one_mul]; rfl⟩
variable {C}
theorem IsMonomial.ne_zero (h : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨e, -, he, a, rfl⟩ := h
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero e0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.monomialCoordinates_ne_zero i))
theorem IsMonomial.mul (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], a + b, ?_⟩
  rw [show (∏ i, C.x i ^ (a + b) i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.monomialCoordinates_ne_zero i)]]
  ring
theorem IsMonomial.inv (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  refine ⟨e⁻¹, C.inv_mem he he1, by rw [map_inv₀, he1, inv_one], -a, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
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
theorem IsMonomial.mem_localRing_of_valuation_eq_one (hf : C.IsMonomial f) (h1 : w f = 1) : f ∈ C.R := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  have ha : a = 0 := by
    apply C.valIndep.2
    rw [map_mul, he1, one_mul, map_prod] at h1
    simpa only [map_zpow₀] using h1
  rw [ha]
  simpa using he
theorem IsMonomial.of_valuation_sub_div_lt_one (hf : C.IsMonomial f) (h : (g - f) / f ∈ C.R) (h1 : w ((g - f) / f) < 1) : C.IsMonomial g := by
  have f0 := hf.ne_zero
  have hg : g = (1 + (g - f) / f) * f := by rw [add_mul, div_mul_cancel₀ _ f0]; ring
  have hu : w (1 + (g - f) / f) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  rw [hg]
  exact (C.isMonomial_of_valuation_eq_one (add_mem C.R.one_mem h) hu).mul hf
theorem IsMonomial.of_localRing_le {C' : MonomialChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.IsMonomial (C.x i)) (hf : C.IsMonomial f) :
    C'.IsMonomial f := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  exact (C'.isMonomial_of_valuation_eq_one (hR he) he1).mul (IsMonomial.prod _ fun i _ => (hx i).zpow _)
theorem IsMultipleOfFullMonomial.mem_localRing (hf : C.IsMultipleOfFullMonomial f) : f ∈ C.R := by
  have h0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.monomialCoordinates_ne_zero i
  have : f = (f / ∏ i, C.x i) * ∏ i, C.x i := (div_mul_cancel₀ f h0).symm
  rw [this]
  exact mul_mem hf (prod_mem fun i _ => (C.x_mem i).1)
theorem IsMultipleOfFullMonomial.mul_left (hg : g ∈ C.R) (hf : C.IsMultipleOfFullMonomial f) : C.IsMultipleOfFullMonomial (g * f) := by
  show g * f / _ ∈ C.R
  rw [mul_div_assoc]
  exact mul_mem hg hf
theorem IsMultipleOfFullMonomial.add (hf : C.IsMultipleOfFullMonomial f) (hg : C.IsMultipleOfFullMonomial g) : C.IsMultipleOfFullMonomial (f + g) := by
  show (f + g) / _ ∈ C.R
  rw [add_div]
  exact add_mem hf hg
theorem IsMultipleOfFullMonomial.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, C.IsMultipleOfFullMonomial (F a)) :
    C.IsMultipleOfFullMonomial (∑ a ∈ s, F a) := by
  show (∑ a ∈ s, F a) / _ ∈ C.R
  rw [Finset.sum_div]
  exact sum_mem fun a ha => h a ha
theorem isMultipleOfFullMonomial_zero : C.IsMultipleOfFullMonomial 0 := by
  show 0 / _ ∈ C.R
  rw [zero_div]
  exact zero_mem _
theorem HasParameters.isMonomial_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasParameters x y) :
    C.IsMonomial f ↔ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = e * laurentMonomial x a := by
  obtain ⟨hr, hc, hx, -⟩ := h
  subst hr
  have : C.x = x := funext fun i => by rw [hx i]; rfl
  subst this
  exact Iff.rfl
theorem HasParameters.isMultipleOfFullMonomial_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasParameters x y) :
    C.IsMultipleOfFullMonomial f ↔ f / ∏ i, x i ∈ C.R := by
  obtain ⟨hr, hc, hx, -⟩ := h
  subst hr
  have : C.x = x := funext fun i => by rw [hx i]; rfl
  subst this
  exact Iff.rfl
theorem HasParameters.range_monomialCoordinates_and_parameters {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasParameters x y) :
    Set.range C.x = Set.range x ∧ Set.range C.y = Set.range y := by
  obtain ⟨hr, hc, hx, hy⟩ := h
  subst hr hc
  have h1 : C.x = x := funext fun i => by rw [hx i]; rfl
  have h2 : C.y = y := funext fun i => by rw [hy i]; rfl
  rw [h1, h2]
  exact ⟨rfl, rfl⟩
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
theorem exists_subalgebra_hasMonomialDenominator_iff (C : MonomialChart w K) (A : Subalgebra k Ω) :
    ∃ D : Subalgebra k Ω, A ≤ D ∧ ∀ f, f ∈ D ↔ C.HasMonomialDenominator A f :=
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
theorem HasMonomialDenominator.of_localRing_le {C' : MonomialChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.IsMonomial (C.x i)) (hA : A ≤ A')
    (hf : C.HasMonomialDenominator A f) : C'.HasMonomialDenominator A' f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  exact ⟨b, hA hb, hbm.of_localRing_le hR hx, hA hfb⟩
theorem HasMonomialDenominatorsOver.mono (h : C.HasMonomialDenominatorsOver A) (h1 : A ≤ A') (h2 : A' ≤ C.R) : C.HasMonomialDenominatorsOver A' :=
  ⟨h2, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := h.2 f hf
    exact ⟨b, h1 hb, hbm, h1 hfb⟩⟩
theorem HasMonomialDenominatorsOver.of_hasMonomialDenominator (h : C.HasMonomialDenominatorsOver A') (h1 : A ≤ C.R) (h2 : ∀ g ∈ A', C.HasMonomialDenominator A g) : C.HasMonomialDenominatorsOver A :=
  ⟨h1, fun f hf => HasMonomialDenominator.trans h2 (h.2 f hf)⟩
theorem hasMonomialDenominatorsOver_of_localRing_eq {B : Subalgebra k Ω} (hB : C.R = localizationAtCenterSubalgebra w B) (h1 : A ≤ C.R)
    (h2 : ∀ g ∈ B, C.HasMonomialDenominator A g) : C.HasMonomialDenominatorsOver A := by
  refine ⟨h1, fun f hf => ?_⟩
  have hBR : B ≤ C.R := by rw [hB]; exact le_localizationAtCenterSubalgebra B
  rw [hB] at hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_localizationAtCenterSubalgebra.1 hf
  exact HasMonomialDenominator.div (h2 g hg) (h2 h hh) (C.isMonomial_of_valuation_eq_one (hBR hh) hh1)
theorem IsDominatedBy.refl (C : MonomialChart w K) : C.IsDominatedBy C := ⟨⟨le_rfl, fun _ hf => HasMonomialDenominator.of_mem hf⟩, C.isMonomial_monomialCoordinates⟩
theorem IsDominatedBy.localRing_le {C' : MonomialChart w K} (h : C.IsDominatedBy C') : C.R ≤ C'.R := h.1.1
theorem IsDominatedBy.isMonomial {C' : MonomialChart w K} (h : C.IsDominatedBy C') (hf : C.IsMonomial f) : C'.IsMonomial f := hf.of_localRing_le h.1.1 h.2
theorem IsDominatedBy.trans {C' C'' : MonomialChart w K} (h : C.IsDominatedBy C') (h' : C'.IsDominatedBy C'') : C.IsDominatedBy C'' :=
  ⟨HasMonomialDenominatorsOver.of_hasMonomialDenominator h'.1 (h.localRing_le.trans h'.localRing_le) fun g hg => HasMonomialDenominator.of_localRing_le h'.localRing_le h'.2 le_rfl (h.1.2 g hg),
   fun i => h'.isMonomial (h.2 i)⟩
theorem HasMonomialDenominatorsOver.of_isDominatedBy {C' : MonomialChart w K} (h : C.HasMonomialDenominatorsOver A) (h' : C.IsDominatedBy C') : C'.HasMonomialDenominatorsOver A :=
  HasMonomialDenominatorsOver.of_hasMonomialDenominator h'.1 (h.1.trans h'.localRing_le) fun g hg => HasMonomialDenominator.of_localRing_le h'.localRing_le h'.2 le_rfl (h.2 g hg)
end MonomialChart

end Desingularization.SemistableReduction.LocalMonomialization
