import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace ValuationChart
variable {K K' : IntermediateField k Ω} (C : ValuationChart w K) {A A' : Subalgebra k Ω} {f g : Ω}

theorem exists_isAffineModel : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ w K B ∧ C.R = centerSubalgebra w B := by
  obtain ⟨κ, B, hB, h⟩ := C.aff
  exact ⟨κ, B, hB, SetLike.coe_injective (h.trans (coe_centerSubalgebra (w := w) B).symm)⟩
theorem centerSubalgebra_centerRing : centerSubalgebra w C.R = C.R := by
  obtain ⟨κ, B, -, h⟩ := C.exists_isAffineModel
  rw [h, centerSubalgebra_centerSubalgebra]
theorem valuation_le_one (hf : f ∈ C.R) : w f ≤ 1 := by
  obtain ⟨κ, B, hB, h⟩ := C.exists_isAffineModel
  rw [h] at hf
  exact centerSubalgebra_le_one hB.2.1 f hf
theorem mem_of_mem_centerRing (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨κ, B, hB, h⟩ := C.exists_isAffineModel
  rw [h] at hf
  exact centerSubalgebra_le_toSubalgebra (fun g hg => (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩) hf
theorem inv_mem (hf : f ∈ C.R) (h1 : w f = 1) : f⁻¹ ∈ C.R := by
  obtain ⟨κ, B, -, h⟩ := C.exists_isAffineModel
  rw [h] at hf ⊢
  exact inv_mem_centerSubalgebra hf h1
theorem exists_eq_div (hf : f ∈ K) : ∃ g ∈ C.R, ∃ h ∈ C.R, h ≠ 0 ∧ f = g / h := by
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨g, hBR hg, h, hBR hh, h0, rfl⟩
private lemma isNoetherianRing_subringClosure_range_union (A : Type u) [Field A] (ψ : A →+* Ω) (s : Finset Ω) :
    IsNoetherianRing (Subring.closure (Set.range ψ ∪ (s : Set Ω))) := by
  letI := ψ.toAlgebra
  have h : Subring.closure (Set.range ψ ∪ (s : Set Ω)) = (Algebra.adjoin A (s : Set Ω)).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure]; rfl
  rw [h]
  have : Algebra.FiniteType A (Algebra.adjoin A (s : Set Ω)) :=
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  exact Algebra.FiniteType.isNoetherianRing A (Algebra.adjoin A (s : Set Ω))
theorem isNoetherianRing_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : IsNoetherianRing C.R := by
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨hκB, -, S, hS⟩ := hB.1
  have hcl : B.toSubring = Subring.closure (Set.range κ.subtype ∪ (S : Set Ω)) := by
    apply le_antisymm
    · rw [hS, Algebra.adjoin_eq_ring_closure]
      apply (Subring.closure_le).2
      rintro x (⟨c, rfl⟩ | hx | hx)
      · exact Subring.subset_closure (Or.inl ⟨⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩, rfl⟩)
      · exact Subring.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
      · exact Subring.subset_closure (Or.inr hx)
    · apply (Subring.closure_le).2
      rintro x (⟨c, rfl⟩ | hx)
      · exact Subalgebra.mem_toSubring.2 (hκB c c.2)
      · show x ∈ B
        rw [hS]
        exact Algebra.subset_adjoin (Or.inr hx)
  have : IsNoetherianRing B := by
    have h := isNoetherianRing_subringClosure_range_union (↥κ) κ.subtype S
    rw [← hcl] at h
    exact h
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
    · have hz : (z : Ω) ∈ centerSubalgebra w B := by rw [← hR]; exact z.2
      obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 hz
      have h0 : h ≠ 0 := by intro h'; rw [h'] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B C.R x : C.R) : Ω) = algebraMap B C.R y := congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  exact IsLocalization.isNoetherianRing M C.R inferInstance
theorem monomialCoords_ne_zero (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i
theorem coords_mem (i : C.CoordinateIndex) : C.coords i ∈ C.R := by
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
  exact memIdealSpan_sum_elim.2 (C.max_eq f hf h1)
theorem isMonomial_iff : C.IsMonomial f ↔ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = e * laurentMonomial C.x a := Iff.rfl
theorem isMonomial_of_valuation_eq_one (hf : f ∈ C.R) (h1 : w f = 1) : C.IsMonomial f := ⟨f, hf, h1, 0, by simp⟩
theorem isMonomial_one : C.IsMonomial 1 := C.isMonomial_of_valuation_eq_one C.R.one_mem (map_one w)
theorem isMonomial_monomialCoords (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, C.R.one_mem, map_one w, Pi.single i 1, ?_⟩
  rw [one_mul]
  exact (laurentMonomial_single (u := C.x) i).symm
theorem isMonomial_laurentMonomial (a : Fin C.r → ℤ) : C.IsMonomial (laurentMonomial C.x a) :=
  ⟨1, C.R.one_mem, map_one w, a, by rw [one_mul]; rfl⟩
variable {C}
theorem IsMonomial.ne_zero (h : C.IsMonomial f) : f ≠ 0 := by
  obtain ⟨e, -, he, a, rfl⟩ := h
  have e0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero e0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.monomialCoords_ne_zero i))
theorem IsMonomial.mem (h : C.IsMonomial f) : f ∈ K := by
  obtain ⟨e, heR, -, a, rfl⟩ := h
  exact mul_mem (C.mem_of_mem_centerRing heR) (prod_mem fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _)
theorem IsMonomial.mul (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], a + b, ?_⟩
  rw [show (∏ i, C.x i ^ (a + b) i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.monomialCoords_ne_zero i)]]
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
theorem IsMonomial.mem_centerRing_of_valuation_eq_one (hf : C.IsMonomial f) (h1 : w f = 1) : f ∈ C.R := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  have ha : a = 0 := by
    apply C.valIndep.2
    rw [map_mul, he1, one_mul, map_prod] at h1
    simpa only [map_zpow₀] using h1
  rw [ha]
  simpa using he
theorem IsMonomial.of_le {C' : ValuationChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.IsMonomial (C.x i)) (hf : C.IsMonomial f) :
    C'.IsMonomial f := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  exact (C'.isMonomial_of_valuation_eq_one (hR he) he1).mul (IsMonomial.prod _ fun i _ => (hx i).zpow _)
theorem IsMultipleOfFullMonomial.mul_left (hg : g ∈ C.R) (hf : C.IsMultipleOfFullMonomial f) : C.IsMultipleOfFullMonomial (g * f) := by
  show g * f / _ ∈ C.R
  rw [mul_div_assoc]
  exact mul_mem hg hf
theorem HasParams.isMonomial_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasParams x y) :
    C.IsMonomial f ↔ ∃ e ∈ C.R, w e = 1 ∧ ∃ a, f = e * laurentMonomial x a := by
  obtain ⟨hr, hc, hx, -⟩ := h
  subst hr
  have : C.x = x := funext fun i => by rw [hx i]; rfl
  subst this
  exact Iff.rfl
theorem HasParams.isMultipleOfFullMonomial_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h : C.HasParams x y) :
    C.IsMultipleOfFullMonomial f ↔ f / ∏ i, x i ∈ C.R := by
  obtain ⟨hr, hc, hx, -⟩ := h
  subst hr
  have : C.x = x := funext fun i => by rw [hx i]; rfl
  subst this
  exact Iff.rfl
theorem HasMonomialDenIn.of_mem (hf : f ∈ A) : C.HasMonomialDenIn A f := ⟨1, A.one_mem, C.isMonomial_one, by rwa [mul_one]⟩
theorem HasMonomialDenIn.add (hf : C.HasMonomialDenIn A f) (hg : C.HasMonomialDenIn A g) : C.HasMonomialDenIn A (f + g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * b', mul_mem hb hb', hbm.mul hbm', ?_⟩
  have : (f + g) * (b * b') = f * b * b' + g * b' * b := by ring
  rw [this]
  exact add_mem (mul_mem hfb hb') (mul_mem hgb hb)
theorem HasMonomialDenIn.mul (hf : C.HasMonomialDenIn A f) (hg : C.HasMonomialDenIn A g) : C.HasMonomialDenIn A (f * g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * b', mul_mem hb hb', hbm.mul hbm', ?_⟩
  have : f * g * (b * b') = (f * b) * (g * b') := by ring
  rw [this]
  exact mul_mem hfb hgb
theorem HasMonomialDenIn.div (hf : C.HasMonomialDenIn A f) (hg : C.HasMonomialDenIn A g) (hm : C.IsMonomial g) : C.HasMonomialDenIn A (f / g) := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨b', hb', hbm', hgb⟩ := hg
  refine ⟨b * (g * b'), mul_mem hb hgb, hbm.mul (hm.mul hbm'), ?_⟩
  have : f / g * (b * (g * b')) = f * b * b' := by
    rw [div_mul_eq_mul_div, div_eq_iff hm.ne_zero]; ring
  rw [this]
  exact mul_mem hfb hb'
theorem exists_subalgebra_hasMonomialDenIn (C : ValuationChart w K) (A : Subalgebra k Ω) :
    ∃ D : Subalgebra k Ω, A ≤ D ∧ ∀ f, f ∈ D ↔ C.HasMonomialDenIn A f :=
  ⟨{ carrier := {f | C.HasMonomialDenIn A f}
     mul_mem' := fun ha hb => HasMonomialDenIn.mul ha hb
     add_mem' := fun ha hb => HasMonomialDenIn.add ha hb
     algebraMap_mem' := fun c => HasMonomialDenIn.of_mem (A.algebraMap_mem c) },
   fun _ hf => HasMonomialDenIn.of_mem hf, fun _ => Iff.rfl⟩
theorem HasMonomialDenIn.trans (hA : ∀ g ∈ A', C.HasMonomialDenIn A g) (hf : C.HasMonomialDenIn A' f) : C.HasMonomialDenIn A f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  obtain ⟨c, hc, hcm, hfbc⟩ := hA _ hfb
  obtain ⟨d, hd, hdm, hbd⟩ := hA _ hb
  refine ⟨b * d * c, mul_mem hbd hc, (hbm.mul hdm).mul hcm, ?_⟩
  have : f * (b * d * c) = f * b * c * d := by ring
  rw [this]
  exact mul_mem hfbc hd
theorem HasMonomialDenIn.of_le {C' : ValuationChart w K'} (hR : C.R ≤ C'.R) (hx : ∀ i, C'.IsMonomial (C.x i)) (hA : A ≤ A')
    (hf : C.HasMonomialDenIn A f) : C'.HasMonomialDenIn A' f := by
  obtain ⟨b, hb, hbm, hfb⟩ := hf
  exact ⟨b, hA hb, hbm.of_le hR hx, hA hfb⟩
theorem HasMonomialDenominators.mono (h : C.HasMonomialDenominators A) (h1 : A ≤ A') (h2 : A' ≤ C.R) : C.HasMonomialDenominators A' :=
  ⟨h2, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := h.2 f hf
    exact ⟨b, h1 hb, hbm, h1 hfb⟩⟩
theorem HasMonomialDenominators.of_hasMonomialDenIn (h : C.HasMonomialDenominators A') (h1 : A ≤ C.R) (h2 : ∀ g ∈ A', C.HasMonomialDenIn A g) : C.HasMonomialDenominators A :=
  ⟨h1, fun f hf => HasMonomialDenIn.trans h2 (h.2 f hf)⟩
theorem hasMonomialDenominators_of_eq_centerSubalgebra {B : Subalgebra k Ω} (hB : C.R = centerSubalgebra w B) (h1 : A ≤ C.R)
    (h2 : ∀ g ∈ B, C.HasMonomialDenIn A g) : C.HasMonomialDenominators A := by
  refine ⟨h1, fun f hf => ?_⟩
  have hBR : B ≤ C.R := by rw [hB]; exact le_centerSubalgebra B
  rw [hB] at hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
  exact HasMonomialDenIn.div (h2 g hg) (h2 h hh) (C.isMonomial_of_valuation_eq_one (hBR hh) hh1)
theorem IsDominatedBy.refl (C : ValuationChart w K) : C.IsDominatedBy C := ⟨⟨le_rfl, fun _ hf => HasMonomialDenIn.of_mem hf⟩, C.isMonomial_monomialCoords⟩
theorem IsDominatedBy.centerRing_le {C' : ValuationChart w K} (h : C.IsDominatedBy C') : C.R ≤ C'.R := h.1.1
theorem IsDominatedBy.isMonomial {C' : ValuationChart w K} (h : C.IsDominatedBy C') (hf : C.IsMonomial f) : C'.IsMonomial f := hf.of_le h.1.1 h.2
theorem IsDominatedBy.trans {C' C'' : ValuationChart w K} (h : C.IsDominatedBy C') (h' : C'.IsDominatedBy C'') : C.IsDominatedBy C'' :=
  ⟨HasMonomialDenominators.of_hasMonomialDenIn h'.1 (h.centerRing_le.trans h'.centerRing_le) fun g hg => HasMonomialDenIn.of_le h'.centerRing_le h'.2 le_rfl (h.1.2 g hg),
   fun i => h'.isMonomial (h.2 i)⟩
theorem HasMonomialDenominators.of_isDominatedBy {C' : ValuationChart w K} (h : C.HasMonomialDenominators A) (h' : C.IsDominatedBy C') : C'.HasMonomialDenominators A :=
  HasMonomialDenominators.of_hasMonomialDenIn h'.1 (h.1.trans h'.centerRing_le) fun g hg => HasMonomialDenIn.of_le h'.centerRing_le h'.2 le_rfl (h.2 g hg)
end ValuationChart

end Desingularization.LogResolution.LocalMonomialization
