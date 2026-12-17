import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartsOfAffineModels
import Desingularization.LogResolution.AbhyankarInequality.IndependentValuesResidues
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIndependence
open Desingularization.LogResolution.ThickLocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def valuationSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : Subalgebra k Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' {a b} ha hb := by
    show w (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := by
    show w (algebraMap k Ω c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [hw c hc]

theorem exists_surjective_residueMap (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (ρ : valuationSubalgebra hw →ₐ[k] κ),
      Function.Surjective ρ ∧ ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1 := by
  classical
  let I : Ideal (valuationSubalgebra hw) :=
    { carrier := {f | w (f : Ω) < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show w ((c : Ω) * x) < 1
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (by positivity) hx }
  have hI : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x hIdealLe hx hxJ => ?_⟩
    · have : w ((1 : valuationSubalgebra hw) : Ω) < 1 := h
      simp at this
    · have h1 : w (x : Ω) = 1 := le_antisymm x.2 (not_lt.mp hx)
      have hx0 : (x : Ω) ≠ 0 := fun h0 => by simp [h0] at h1
      have hinv : (x : Ω)⁻¹ ∈ valuationSubalgebra hw := by
        show w (x : Ω)⁻¹ ≤ 1
        rw [map_inv₀, h1, inv_one]
      have : (⟨(x : Ω)⁻¹, hinv⟩ : valuationSubalgebra hw) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
      rw [← this]; exact J.mul_mem_left _ hxJ
  let _ : Field (valuationSubalgebra hw ⧸ I) := Ideal.Quotient.field I
  refine ⟨valuationSubalgebra hw ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ k I,
    Ideal.Quotient.mkₐ_surjective k I, fun f => ?_⟩
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rfl

section
variable (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {κ : Type u} [Field κ] [Algebra k κ]
  (ρ : valuationSubalgebra hw →ₐ[k] κ) (hρ : ∀ f : valuationSubalgebra hw, ρ f = 0 ↔ w f < 1)
include hρ
theorem algebraicIndependentResidues_iff {m : ℕ} (W : Fin m → valuationSubalgebra hw) :
    Desingularization.AlgebraicIndependentResidues k w (fun l => (W l : Ω)) ↔ AlgebraicIndependent k (fun l => ρ (W l)) := by
  have key : ∀ P : MvPolynomial (Fin m) k, MvPolynomial.aeval (fun l => (W l : Ω)) P =
      ((MvPolynomial.aeval W P : valuationSubalgebra hw) : Ω) := fun P =>
    (DFunLike.congr_fun (MvPolynomial.comp_aeval W (valuationSubalgebra hw).val) P).symm
  have key2 : ∀ P : MvPolynomial (Fin m) k, MvPolynomial.aeval (fun l => ρ (W l)) P =
      ρ (MvPolynomial.aeval W P) := fun P =>
    (DFunLike.congr_fun (MvPolynomial.comp_aeval W ρ) P).symm
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [key2, hρ, ← key, h1] at hP
    exact lt_irrefl _ hP
  · intro h P hne
    rw [key]
    rcases (show w (MvPolynomial.aeval W P : Ω) ≤ 1 from (MvPolynomial.aeval W P).2).lt_or_eq with hlt | heq
    · exact absurd (h P (by rw [key2, hρ]; exact hlt)) hne
    · exact heq

end

theorem aeval_fin_cons {n : ℕ} (f : Ω) (W : Fin n → Ω) (P : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial.aeval (Fin.cons f W : Fin (n + 1) → Ω) P =
      ((MvPolynomial.finSuccEquiv k n P).map (MvPolynomial.aeval W).toRingHom).eval f := by
  rw [eval_map]
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem exists_monic_of_not_algebraicIndependentResidues_cons (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {R : Subalgebra k Ω} (hR : ∀ f ∈ R, w f ≤ 1)
    (hinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) {n : ℕ} {W : Fin n → Ω} (hWR : ∀ l, W l ∈ R) (hW : Desingularization.AlgebraicIndependentResidues k w W) {f : Ω}
    (hf : w f ≤ 1) (hn : ¬ Desingularization.AlgebraicIndependentResidues k w (Fin.cons f W : Fin (n + 1) → Ω)) :
    ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1 := by
  unfold Desingularization.AlgebraicIndependentResidues at hn
  push Not at hn
  obtain ⟨P, hP, h1⟩ := hn
  have hmem : ∀ {m : ℕ} (S : Subalgebra k Ω) (U : Fin m → Ω), (∀ l, U l ∈ S) → ∀ P : MvPolynomial (Fin m) k,
      MvPolynomial.aeval U P ∈ S := fun S U hU P => by
    have : MvPolynomial.aeval U P ∈ Algebra.adjoin k (Set.range U) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
    exact Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hU l) this
  have h2 : w (MvPolynomial.aeval (Fin.cons f W : Fin (n + 1) → Ω) P) < 1 :=
    lt_of_le_of_ne (hmem (valuationSubalgebra hw) _ (fun l => Fin.cases hf (fun j => hR _ (hWR j)) l) P) h1
  rw [aeval_fin_cons] at h2
  set Q := MvPolynomial.finSuccEquiv k n P
  have hQ : Q ≠ 0 := by simpa [Q] using hP
  have hc : w (MvPolynomial.aeval W Q.leadingCoeff) = 1 := hW _ (leadingCoeff_ne_zero.2 hQ)
  have hc0 : (MvPolynomial.aeval W).toRingHom Q.leadingCoeff ≠ 0 := fun h => by
    rw [show MvPolynomial.aeval W Q.leadingCoeff = 0 from h] at hc; simp at hc
  refine ⟨C (MvPolynomial.aeval W Q.leadingCoeff)⁻¹ * Q.map (MvPolynomial.aeval W).toRingHom, ?_, fun i => ?_, ?_⟩
  · refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hc0]
    exact inv_mul_cancel₀ hc0
  · rw [coeff_C_mul, coeff_map]
    exact R.mul_mem (hinv _ (hmem R W hWR _) hc) (hmem R W hWR _)
  · rw [eval_mul, eval_C, map_mul, map_inv₀, hc, inv_one, one_mul]; exact h2

theorem bddAbove_card_algebraicIndependentResidues (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) [Algebra.EssFiniteType k Ω] :
    BddAbove {m | ∃ W : Fin m → Ω, Desingularization.AlgebraicIndependentResidues k w W} := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k Ω)
  refine ⟨n, fun m ⟨W, hW⟩ => ?_⟩
  have h := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependent_sum_elim (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_of_fin_zero (v := w) fun i => i.elim0) hW).lift_cardinalMk_le_trdeg
  rw [hn] at h
  simp at h
  exact_mod_cast h

theorem exists_monic_of_algebraicIndependentResidues (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) [Algebra.EssFiniteType k Ω] {R : Subalgebra k Ω}
    (hR : ∀ f ∈ R, w f ≤ 1) (hinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) {W : Fin (Desingularization.residueTrdeg k w) → Ω} (hWR : ∀ l, W l ∈ R)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) {f : Ω} (hf : w f ≤ 1) :
    ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1 :=
  exists_monic_of_not_algebraicIndependentResidues_cons hw hR hinv hWR hW hf fun h => by
    have : Desingularization.residueTrdeg k w + 1 ≤ Desingularization.residueTrdeg k w := le_csSup (bddAbove_card_algebraicIndependentResidues hw) ⟨_, h⟩
    omega

theorem exists_algebraicIndependentResidues_of_integral (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) [Algebra.EssFiniteType k Ω] {R : Subalgebra k Ω}
    (hR : ∀ f ∈ R, w f ≤ 1) (hinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (hint : ∀ f, w f ≤ 1 → ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1) :
    ∃ W : Fin (Desingularization.residueTrdeg k w) → Ω, (∀ l, W l ∈ R) ∧ Desingularization.AlgebraicIndependentResidues k w W := by
  classical
  have h0 : Desingularization.AlgebraicIndependentResidues k w (Fin.elim0 : Fin 0 → Ω) := Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_of_fin_zero hw _
  obtain ⟨U, hU⟩ : Desingularization.residueTrdeg k w ∈ {m | ∃ W : Fin m → Ω, Desingularization.AlgebraicIndependentResidues k w W} := Nat.sSup_mem ⟨0, _, h0⟩ (bddAbove_card_algebraicIndependentResidues hw)
  let T : Set ℕ := {m | ∃ W : Fin m → Ω, (∀ l, W l ∈ R) ∧ Desingularization.AlgebraicIndependentResidues k w W}
  have hTb : BddAbove T := (bddAbove_card_algebraicIndependentResidues hw).mono (by rintro m ⟨W, -, h⟩; exact ⟨W, h⟩)
  obtain ⟨W, hWR, hW⟩ : sSup T ∈ T := Nat.sSup_mem (s := T) ⟨0, Fin.elim0, fun l => l.elim0, h0⟩ hTb
  suffices e : sSup T = Desingularization.residueTrdeg k w from e ▸ ⟨W, hWR, hW⟩
  refine le_antisymm (le_csSup (bddAbove_card_algebraicIndependentResidues hw) ⟨W, hW⟩) ?_
  obtain ⟨F, _, _, ρ, -, hρ⟩ := exists_surjective_residueMap hw
  have e1 : ∀ {m : ℕ} {V : Fin m → Ω}, Desingularization.AlgebraicIndependentResidues k w V → ∀ l, V l ∈ valuationSubalgebra hw := fun {m V} h l =>
    (by simpa using h (MvPolynomial.X l) (MvPolynomial.X_ne_zero l) : w (V l) = 1).le
  let W' : Fin (sSup T) → valuationSubalgebra hw := fun l => ⟨W l, e1 hW l⟩
  let U' : Fin (Desingularization.residueTrdeg k w) → valuationSubalgebra hw := fun l => ⟨U l, e1 hU l⟩
  let A := Algebra.adjoin k (Set.range fun l => ρ (W' l))
  let E := Subalgebra.algebraicClosure A F
  have step : ∀ (S : Subalgebra k Ω) (hS : S ≤ valuationSubalgebra hw), (∀ r (hr : r ∈ S), ρ ⟨r, hS hr⟩ ∈ E) → ∀ f : valuationSubalgebra hw,
      (∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ S) ∧ w (G.eval (f : Ω)) < 1) → ρ f ∈ E := by
    rintro S hS hE f ⟨G, hG, hc, hv⟩
    let φ : S →+* E := ((ρ.toRingHom.comp (Subalgebra.inclusion hS).toRingHom).codRestrict E.toSubring fun r => hE r r.2)
    obtain ⟨G', hG', -, hm⟩ := lifts_and_degree_eq_and_monic (f := S.val.toRingHom)
      ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hG
    have hz : ρ ((G'.map (Subalgebra.inclusion hS).toRingHom).eval f) = 0 := by
      rw [hρ]
      convert hv using 2
      rw [← hG', eval_map, eval_map]
      exact hom_eval₂ G' _ (valuationSubalgebra hw).val.toRingHom f
    have hI : IsIntegral E (ρ f) := ⟨G'.map φ, hm.map φ, by
      rw [eval₂_map, ← hz, eval_map]
      exact (hom_eval₂ G' _ ρ.toRingHom f).symm⟩
    letI : CommRing E := E.toCommRing
    letI : Algebra A E := E.algebra
    letI : Algebra E F := E.toAlgebra
    letI : Algebra A F := A.toAlgebra
    letI : IsScalarTower A E F :=
      IsScalarTower.of_algebraMap_eq (R := A) (S := E) (A := F) fun _ => rfl
    have hinj : Function.Injective (algebraMap E F) := Subtype.val_injective
    have : Algebra.IsAlgebraic A E := ⟨fun a =>
      (isAlgebraic_algebraMap_iff (R := A) (S := E) (A := F) hinj).1 a.2⟩
    exact IsIntegral.trans_isAlgebraic (S := E) (A := F) A hI
  have hRE : ∀ r (hr : r ∈ R), ρ ⟨r, hR r hr⟩ ∈ E := by
    intro r hr
    by_contra hne
    have h1 : AlgebraicIndependent k fun o : Option _ => o.elim (ρ ⟨r, hR r hr⟩) fun l => ρ (W' l) :=
      AlgebraicIndependent.option_iff.2 ⟨(algebraicIndependentResidues_iff hw ρ hρ W').1 hW, hne⟩
    let V : Fin (sSup T + 1) → valuationSubalgebra hw := Fin.cons ⟨r, hR r hr⟩ W'
    have h2 : AlgebraicIndependent k fun l => ρ (V l) := by
      convert h1.comp (finSuccEquiv _) (finSuccEquiv _).injective using 1
      funext l; refine Fin.cases ?_ (fun j => ?_) l <;> simp [V]
    have : sSup T + 1 ≤ sSup T := le_csSup hTb ⟨_, fun l => Fin.cases hr (fun j => hWR j) l, (algebraicIndependentResidues_iff hw ρ hρ V).2 h2⟩
    omega
  have hUi := (algebraicIndependentResidues_iff hw ρ hρ U').1 hU
  have hsub : (Set.range fun l => ρ (U' l)) ⊆ (AlgebraicIndependent.matroid k F).closure (Set.range fun l => ρ (W' l)) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨l, rfl⟩
    exact step R (fun f hf => hR f hf) hRE (U' l) (hint _ (U' l).2)
  have h3 := (AlgebraicIndependent.matroid_indep_iff.2 hUi.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h3
  have h4 := h3.trans (Matroid.eRk_le_encard _ _)
  rw [← Set.image_univ, hUi.injective.encard_image, ← Set.image_univ] at h4
  have h5 := h4.trans (Set.encard_image_le _ _)
  simpa using h5

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIndependence
