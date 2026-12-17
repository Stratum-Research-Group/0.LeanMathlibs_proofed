import Desingularization.SemistableReduction.ChartsOfValuations.MinDegreeDescentNewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
noncomputable section
open Classical
namespace Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K K' : IntermediateField k Ω} {A : Subalgebra k Ω} {G : Polynomial Ω} {θ₀ θ : Ω}

def coeffFinset (p : Polynomial Ω) : Finset Ω := (Finset.range (p.natDegree + 1)).image p.coeff

theorem coeff_mem_of_coeffFinset_subset {S : Subalgebra k Ω} {p : Polynomial Ω} (h : ∀ x ∈ coeffFinset p, x ∈ S) (i : ℕ) :
    p.coeff i ∈ S := by
  by_cases hi : i ≤ p.natDegree
  · exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; exact zero_mem _

theorem mem_of_mem_coeffFinset {S : Set Ω} {p : Polynomial Ω} (h : ∀ i, p.coeff i ∈ S) : ∀ x ∈ coeffFinset p, x ∈ S := by
  intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact h i

theorem coeff_derivative_mem {S : Subalgebra k Ω} {p : Polynomial Ω} (h : ∀ i, p.coeff i ∈ S) (i : ℕ) :
    (derivative p).coeff i ∈ S := by
  rw [Polynomial.coeff_derivative]; exact mul_mem (h _) (add_mem (natCast_mem S i) (one_mem S))

theorem newtonIterate_mem_of_hasMonomialDenominator (hH : IsHenselianRoot w A G θ₀ θ) (C' : MonomialChart w K') (hAR : A ≤ C'.R)
    {D : Subalgebra k Ω} (hAD : A ≤ D) (hD : ∀ f, f ∈ D ↔ C'.HasMonomialDenominator A f) (j : ℕ) :
    newtonIterate G θ₀ j ∈ D := by
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR1 f (hAR hf)
  induction j with
  | zero => exact hAD hH.2.2.1
  | succ j ih =>
    rw [newtonIterate]
    have hθjR : newtonIterate G θ₀ j ∈ C'.R := hH.newtonIterate_mem hAR hR1 C'.localizationAtCenterSubalgebra_localRing j
    have hGd : C'.HasMonomialDenominator A (G.eval (newtonIterate G θ₀ j)) := (hD _).1 (eval_mem (fun i => hAD (hH.2.1 i)) ih)
    have hG'd : C'.HasMonomialDenominator A ((derivative G).eval (newtonIterate G θ₀ j)) :=
      (hD _).1 (eval_mem (coeff_derivative_mem (fun i => hAD (hH.2.1 i))) ih)
    have hmono : C'.IsMonomial ((derivative G).eval (newtonIterate G θ₀ j)) :=
      C'.isMonomial_of_valuation_eq_one (eval_mem (coeff_derivative_mem (fun i => hAR (hH.2.1 i))) hθjR) (hH.valuation_newtonIterate_sub_le hA1 j).2
    exact sub_mem ih ((hD _).2 (hGd.div hG'd hmono))

theorem exists_fg_isHenselianRoot_localRing_eq (hM : ChartMonomialProperties k Ω w) (hAK : A ≤ K.toSubalgebra) (hH : IsHenselianRoot w A G θ₀ θ)
    (C' : MonomialChart w K') (hDen : C'.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin k {θ})) (hIF : C'.IsMultipleOfFullMonomial (G.eval θ₀)) :
    ∃ B1 : Subalgebra k Ω, B1.FG ∧ B1 ≤ K.toSubalgebra ∧ B1 ≤ C'.R ∧ IsHenselianRoot w B1 G θ₀ θ ∧
      C'.R = localizationAtCenterSubalgebra w (B1 ⊔ Algebra.adjoin k {θ}) ∧ ∀ f ∈ B1, C'.HasMonomialDenominator A f := by
  obtain ⟨hAR, hθR, -, -⟩ := le_localRing_and_root_mem_of_isHenselianRoot hH C' hDen hIF
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR1 f (hAR hf)
  obtain ⟨B', hB'aff, hR'⟩ := C'.exists_isAffineModel_localRing_eq
  obtain ⟨S, hS⟩ := hB'aff.1
  have hSR : ∀ g ∈ S, g ∈ C'.R := fun g hg => by
    rw [hR']; apply le_localizationAtCenterSubalgebra B'; rw [← hS]; exact Algebra.subset_adjoin hg
  have hP := fun g (hg : g ∈ S) => exists_div_eval_newtonIterate_mem_localRing hM hH C' hDen hIF (hSR g hg)
  choose! a b j ha hb hgab hu hmono hab hGb using hP
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenominator_iff A
  set T : Finset Ω := insert θ₀ (coeffFinset G ∪ S.biUnion fun g => coeffFinset (a g) ∪ coeffFinset (b g) ∪
    {newtonIterate G θ₀ (j g), (a g).eval (newtonIterate G θ₀ (j g)) / (b g).eval (newtonIterate G θ₀ (j g)),
      G.eval (newtonIterate G θ₀ (j g)) / (b g).eval (newtonIterate G θ₀ (j g)) ^ 2}) with hTdef
  have hA3 : ∀ t ∈ A, t ∈ K ∧ t ∈ C'.R ∧ t ∈ D := fun t h => ⟨hAK h, hAR h, hAD h⟩
  have hT : ∀ t ∈ T, t ∈ K ∧ t ∈ C'.R ∧ t ∈ D := by
    intro t ht
    rw [hTdef] at ht
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at ht
    rcases ht with rfl | ht | ⟨g, hg, ht⟩
    · exact hA3 _ hH.2.2.1
    · exact hA3 _ (mem_of_mem_coeffFinset hH.2.1 t ht)
    · have hθK : newtonIterate G θ₀ (j g) ∈ K := hH.newtonIterate_mem_intermediateField hAK (j g)
      have hθR' : newtonIterate G θ₀ (j g) ∈ C'.R := hH.newtonIterate_mem hAR hR1 C'.localizationAtCenterSubalgebra_localRing (j g)
      have hθD : newtonIterate G θ₀ (j g) ∈ D := newtonIterate_mem_of_hasMonomialDenominator hH C' hAR hAD hD (j g)
      have hbK : (b g).eval (newtonIterate G θ₀ (j g)) ∈ K :=
        eval_mem (R := K.toSubalgebra) (fun i => hAK (hb g hg i)) hθK
      have haK : (a g).eval (newtonIterate G θ₀ (j g)) ∈ K :=
        eval_mem (R := K.toSubalgebra) (fun i => hAK (ha g hg i)) hθK
      have hGK : G.eval (newtonIterate G θ₀ (j g)) ∈ K :=
        eval_mem (R := K.toSubalgebra) (fun i => hAK (hH.2.1 i)) hθK
      have hbD : C'.HasMonomialDenominator A ((b g).eval (newtonIterate G θ₀ (j g))) :=
        (hD _).1 (eval_mem (fun i => hAD (hb g hg i)) hθD)
      have haD : C'.HasMonomialDenominator A ((a g).eval (newtonIterate G θ₀ (j g))) :=
        (hD _).1 (eval_mem (fun i => hAD (ha g hg i)) hθD)
      have hGD : C'.HasMonomialDenominator A (G.eval (newtonIterate G θ₀ (j g))) :=
        (hD _).1 (eval_mem (fun i => hAD (hH.2.1 i)) hθD)
      rcases ht with (ht | ht) | rfl | rfl | rfl
      · exact hA3 _ (mem_of_mem_coeffFinset (ha g hg) t ht)
      · exact hA3 _ (mem_of_mem_coeffFinset (hb g hg) t ht)
      · exact ⟨hθK, hθR', hθD⟩
      · exact ⟨div_mem haK hbK, hab g hg, (hD _).2 (haD.div hbD (hmono g hg))⟩
      · exact ⟨div_mem hGK (pow_mem hbK 2), hGb g hg,
          (hD _).2 (hGD.div ((hD _).1 (pow_mem ((hD _).2 hbD) 2)) ((hmono g hg).pow 2))⟩
  set B1 := Algebra.adjoin k (T : Set Ω) with hB1
  have hGensMemAdjoin : ∀ t ∈ T, t ∈ B1 := fun t ht => Algebra.subset_adjoin ht
  have hB1K : B1 ≤ K.toSubalgebra := Algebra.adjoin_le (fun t ht => (hT t ht).1)
  have hB1R : B1 ≤ C'.R := Algebra.adjoin_le (fun t ht => (hT t ht).2.1)
  have hB1D : B1 ≤ D := Algebra.adjoin_le (fun t ht => (hT t ht).2.2)
  have hGB : ∀ i, G.coeff i ∈ B1 := coeff_mem_of_coeffFinset_subset (fun x hx => hGensMemAdjoin x (by
    rw [hTdef]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
  have hTg : ∀ g ∈ S, ∀ x, (x ∈ coeffFinset (a g) ∨ x ∈ coeffFinset (b g) ∨ x = newtonIterate G θ₀ (j g) ∨
      x = (a g).eval (newtonIterate G θ₀ (j g)) / (b g).eval (newtonIterate G θ₀ (j g)) ∨
      x = G.eval (newtonIterate G θ₀ (j g)) / (b g).eval (newtonIterate G θ₀ (j g)) ^ 2) → x ∈ B1 := by
    intro g hg x hx; apply hGensMemAdjoin; rw [hTdef]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
    right; right; exact ⟨g, hg, by tauto⟩
  have hH1 : IsHenselianRoot w B1 G θ₀ θ :=
    ⟨hH.1, hGB, hGensMemAdjoin θ₀ (by rw [hTdef]; exact Finset.mem_insert_self _ _), hH.2.2.2.1, hH.2.2.2.2.1,
      hH.2.2.2.2.2⟩
  have hEle : localizationAtCenterSubalgebra w (B1 ⊔ Algebra.adjoin k {θ}) ≤ C'.R := by
    calc localizationAtCenterSubalgebra w (B1 ⊔ Algebra.adjoin k {θ}) ≤ localizationAtCenterSubalgebra w C'.R :=
          localizationAtCenterSubalgebra_mono (sup_le hB1R (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθR)))
      _ = C'.R := C'.localizationAtCenterSubalgebra_localRing
  have hBE : ∀ x ∈ B1, x ∈ localizationAtCenterSubalgebra w (B1 ⊔ Algebra.adjoin k {θ}) := fun x hx =>
    le_localizationAtCenterSubalgebra _ ((le_sup_left : B1 ≤ B1 ⊔ Algebra.adjoin k {θ}) hx)
  refine ⟨B1, Subalgebra.fg_adjoin_finset T, hB1K, hB1R, hH1, le_antisymm ?_ hEle,
    fun f hf => (hD f).1 (hB1D hf)⟩
  rw [hR']
  apply localizationAtCenterSubalgebra_le_of_le
  rw [← hS]
  refine Algebra.adjoin_le (fun g hg => ?_)
  rw [hgab g hg]
  exact div_eval_mem_localizationAtCenterSubalgebra_sup_adjoin hH1 (fun f hf => hR1 f (hEle hf))
    (fun i => hBE _ (coeff_mem_of_coeffFinset_subset (fun x hx => hTg g hg x (Or.inl hx)) i))
    (fun i => hBE _ (coeff_mem_of_coeffFinset_subset (fun x hx => hTg g hg x (Or.inr (Or.inl hx))) i))
    (hBE _ (hTg g hg _ (by tauto))) (valuation_newtonIterate_sub_lt_one hH hA1 _)
    (hBE _ (hTg g hg _ (by tauto))) (hBE _ (hTg g hg _ (by tauto))) (hu g hg)

end Desingularization.SemistableReduction.Charts.MinimalDegreeDescent
