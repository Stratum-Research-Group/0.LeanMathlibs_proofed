import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.ChartCotangentHomology
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.EpsilonBounds.LogIntegral
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
open Algebra
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

@[reducible] noncomputable def chartAlgebra (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Algebra (valuationRing k w) (restrict w K).integer :=
  FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w K) (fun _ => rfl)

attribute [local instance] chartAlgebra

noncomputable def psi (C : MonomialChart w K) : C.R →ₐ[valuationRing k w] (restrict w K).integer where
  toFun f := ⟨⟨f.1, C.mem_field f.2⟩, C.le_one f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem coe_psi (C : MonomialChart w K) (f : C.R) : (((psi C f : (restrict w K).integer) : K) : Ω) = f := rfl

def toFractionFieldChart (C : MonomialChart w K) (f : C.R) : K := ⟨f.1, C.mem_field f.2⟩

noncomputable def delta (hD : ValuationCharts.IsDualBasis k Ω w) (C : MonomialChart w K) {d : C.Index → Derivation k K Ω} (hd : C.IsDual d) (j : C.Index) :
    Derivation (valuationRing k w) C.R C.R :=
  Derivation.mk'
    { toFun := fun f => ⟨d j (toFractionFieldChart C f), ((hD K C).2 d hd).1 j (toFractionFieldChart C f) f.2⟩
      map_add' := fun a b => Subtype.ext (map_add (d j) (toFractionFieldChart C a) (toFractionFieldChart C b))
      map_smul' := fun a f => Subtype.ext ((d j).map_smul (a : k) (toFractionFieldChart C f)) }
    (fun a b => Subtype.ext ((d j).leibniz (toFractionFieldChart C a) (toFractionFieldChart C b)))

theorem coe_delta (hD : ValuationCharts.IsDualBasis k Ω w) (C : MonomialChart w K) {d : C.Index → Derivation k K Ω} (hd : C.IsDual d) (j : C.Index) (f : C.R) :
    ((delta hD C hd j f : C.R) : Ω) = d j (toFractionFieldChart C f) := rfl

theorem adjoin_lift_eq_top {O : Type*} [CommRing O] [Algebra O Ω] (S : Subalgebra O Ω) (s : Set S) {c : Ω}
    (hc : c ∈ Algebra.adjoin O (Subtype.val '' s)) : ∃ c' ∈ Algebra.adjoin O s, (c' : Ω) = c := by
  have h : (Algebra.adjoin O s).map S.val = Algebra.adjoin O (Subtype.val '' s) := AlgHom.map_adjoin S.val s
  rw [← h] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨c', hc', rfl⟩

def coordinateZero (C : MonomialChart w K) : C.R := ⟨C.x0, C.x0_mem.1⟩
def coordinate (C : MonomialChart w K) (i : Fin C.r) : C.R := ⟨C.x i, (C.x_mem i).1⟩
def chartUnit (C : MonomialChart w K) (q : Fin C.c ⊕ Fin C.s) : C.R := ⟨C.parameter (Sum.inr q), C.t_mem _⟩

theorem coe_t_chart (C : MonomialChart w K) (j : C.Index) : ((Sum.elim (coordinate C) (chartUnit C) j : C.R) : Ω) = C.parameter j := by
  rcases j with i | q <;> rfl

theorem coe_nu_chart (C : MonomialChart w K) (j : C.Index) : ((Sum.elim (coordinate C) (fun _ => 1) j : C.R) : Ω) = C.valuation j := by
  rcases j with i | q <;> rfl

theorem map_generators (C : MonomialChart w K) :
    Subtype.val '' (insert (coordinateZero C) (Set.range (Sum.elim (coordinate C) (chartUnit C)))) = insert C.x0 (Set.range C.parameter) := by
  rw [Set.image_insert_eq, ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext fun j => coe_t_chart C j)

theorem isUnit_chart (C : MonomialChart w K) (f : C.R) (h : w (f : Ω) = 1) : IsUnit f := by
  have h0 : (f : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  exact IsUnit.of_mul_eq_one (⟨(f : Ω)⁻¹, C.inv_mem f.2 h⟩ : C.R) (Subtype.ext (mul_inv_cancel₀ h0))

theorem isStandardSemistableRing_chart (hS : LocalUniformization.StandardForm k Ω w) (C : MonomialChart w K) : ∃ (θ : C.R) (P : Polynomial C.R),
    (∀ i, P.coeff i ∈ Algebra.adjoin (valuationRing k w) (insert (coordinateZero C) (Set.range (Sum.elim (coordinate C) (chartUnit C))))) ∧
    P.eval θ = 0 ∧ IsUnit (P.derivative.eval θ) ∧
    ∀ f : C.R, ∃ a ∈ Algebra.adjoin (valuationRing k w) (insert θ (insert (coordinateZero C) (Set.range (Sum.elim (coordinate C) (chartUnit C))))),
      ∃ b ∈ Algebra.adjoin (valuationRing k w) (insert θ (insert (coordinateZero C) (Set.range (Sum.elim (coordinate C) (chartUnit C))))), IsUnit b ∧ f * b = a := by
  obtain ⟨-, θ, G, -, hGc, hGθ, hG', -, hR⟩ := hS K C
  have hθR : θ ∈ C.R := by
    have : θ ∈ (C.R : Set Ω) := by
      rw [hR]
      exact ⟨θ, (le_sup_right : _ ≤ C.base ⊔ Algebra.adjoin (valuationRing k w) {θ}) (Algebra.subset_adjoin rfl), 1, one_mem _, map_one w,
        (div_one θ).symm⟩
    exact this
  have hlift : ∀ i, ∃ c' ∈ Algebra.adjoin (valuationRing k w) (insert (coordinateZero C) (Set.range (Sum.elim (coordinate C) (chartUnit C)))), (c' : Ω) = G.coeff i :=
    fun i => adjoin_lift_eq_top C.R _ (by rw [map_generators]; exact hGc i)
  have hGl : G ∈ Polynomial.lifts (C.R.val : C.R →+* Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c', -, h⟩ := hlift i
    exact ⟨c', h⟩
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts G).1 hGl
  have hev : ∀ Q : Polynomial C.R, ((Q.eval (⟨θ, hθR⟩ : C.R) : C.R) : Ω) = (Q.map (C.R.val : C.R →+* Ω)).eval θ := by
    intro Q
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (C.R.val : C.R →+* Ω) (⟨θ, hθR⟩ : C.R)).symm
  have himg : Subtype.val '' (insert (⟨θ, hθR⟩ : C.R) (insert (coordinateZero C) (Set.range (Sum.elim (coordinate C) (chartUnit C))))) =
      insert θ (insert C.x0 (Set.range C.parameter)) := by
    rw [Set.image_insert_eq, map_generators]
  have hsup : C.base ⊔ Algebra.adjoin (valuationRing k w) {θ} = Algebra.adjoin (valuationRing k w) (insert θ (insert C.x0 (Set.range C.parameter))) := by
    rw [MonomialChart.base, ← Algebra.adjoin_union, Set.union_singleton]
  refine ⟨⟨θ, hθR⟩, P, fun i => ?_, ?_, ?_, fun f => ?_⟩
  · obtain ⟨c', hc', h⟩ := hlift i
    have : P.coeff i = c' := Subtype.ext (by
      rw [h, ← hP, Polynomial.coeff_map]; rfl)
    rw [this]; exact hc'
  · apply Subtype.ext
    rw [hev, hP, hGθ]; rfl
  · apply isUnit_chart
    rw [hev, ← Polynomial.derivative_map, hP]; exact hG'
  · have hf : (f : Ω) ∈ (C.R : Set Ω) := f.2
    rw [hR, hsup] at hf
    obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf
    obtain ⟨g', hg', rfl⟩ := adjoin_lift_eq_top C.R _ (by rw [himg]; exact hg)
    obtain ⟨h', hh', rfl⟩ := adjoin_lift_eq_top C.R _ (by rw [himg]; exact hh)
    have hh0 : (h' : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
    exact ⟨g', hg', h', hh', isUnit_chart C h' hh1, Subtype.ext (by
      change (f : Ω) * h' = g'
      rw [hfe, div_mul_cancel₀ _ hh0])⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
