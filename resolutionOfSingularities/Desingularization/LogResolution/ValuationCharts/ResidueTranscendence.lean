import Desingularization.LogResolution.ValuationCharts.Monomials
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalMonomialization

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

theorem mem_valuationSubalgebra_iff (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {f : Ω} :
    f ∈ valuationSubalgebra hw ↔ w f ≤ 1 := Iff.rfl

theorem exists_surjective_residue_algHom (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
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
    refine ⟨fun h => ?_, fun J x hLe hx hxJ => ?_⟩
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

theorem ResidueIndependence.valuation_eq_one {m : ℕ} {W : Fin m → Ω} (h : Desingularization.AlgebraicIndependentResidues k w W) (l : Fin m) : w (W l) = 1 := by
  simpa using h (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)

namespace ResidueExtension
theorem apply_eval_map {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (G : R[X]) (g : R →+* S) (ψ : S →+* T) (x : S) :
    ψ ((G.map g).eval x) = (G.map (ψ.comp g)).eval (ψ x) := by
  rw [eval_map, eval_map, hom_eval₂]
theorem exists_mul_coeff_mem_adjoin {κ : Type*} [Field κ] [Algebra k κ] (S : Set κ) (p : (IntermediateField.adjoin k S)[X]) :
    ∃ d ∈ Algebra.adjoin k S, d ≠ 0 ∧ ∀ n, d * (p.coeff n : κ) ∈ Algebra.adjoin k S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d, hd, hd0, hdp⟩ := hp
    obtain ⟨e, he, he0, heq⟩ := hq
    refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, fun n => ?_⟩
    have : d * e * ((p + q).coeff n : κ) = e * (d * p.coeff n) + d * (e * q.coeff n) := by
      simp only [coeff_add, IntermediateField.coe_add]; ring
    rw [this]; exact add_mem (mul_mem he (hdp n)) (mul_mem hd (heq n))
  | monomial n c =>
    obtain ⟨r, hr, s, hs, hc⟩ := IntermediateField.mem_adjoin_iff_div.1 c.2
    by_cases hs0 : s = 0
    · refine ⟨1, one_mem _, one_ne_zero, fun j => ?_⟩
      have : (c : κ) = 0 := by rw [hc, hs0, div_zero]
      rw [Polynomial.coeff_monomial_apply]; split_ifs <;> simp [this]
    · refine ⟨s, hs, hs0, fun j => ?_⟩
      rw [Polynomial.coeff_monomial_apply]; split_ifs
      · rw [hc, mul_div_cancel₀ _ hs0]; exact hr
      · simp
theorem isSeparable_of_aeval_derivative_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E] (q : F[X]) (a : E)
    (h0 : aeval a q = 0) (h1 : aeval a (derivative q) ≠ 0) : IsSeparable F a := by
  have hq : q ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral F a := IsAlgebraic.isIntegral (⟨q, hq, h0⟩ : IsAlgebraic F a)
  obtain ⟨r, hr⟩ := minpoly.dvd F a h0
  have : aeval a (derivative (minpoly F a)) ≠ 0 := by
    intro h; apply h1
    rw [hr, derivative_mul]; simp [h, minpoly.aeval]
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 (fun h => this (by simp [h]))
end ResidueExtension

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

theorem mem_adjoin_image_residue_iff (s : Set (valuationSubalgebra hw)) (a : κ) :
    a ∈ IntermediateField.adjoin k (ρ '' s) ↔
      ∃ f : valuationSubalgebra hw, (f : Ω) ∈ centerSubalgebra w (Algebra.adjoin k (Subtype.val '' s)) ∧ ρ f = a := by
  have hmap : (Algebra.adjoin k s).map (valuationSubalgebra hw).val = Algebra.adjoin k (Subtype.val '' s) :=
    AlgHom.map_adjoin _ _
  have hmapρ : (Algebra.adjoin k s).map ρ = Algebra.adjoin k (ρ '' s) := AlgHom.map_adjoin _ _
  have unit : ∀ h : valuationSubalgebra hw, w (h : Ω) = 1 ↔ ρ h ≠ 0 := fun h => by
    rw [Ne, hρ]
    exact ⟨fun e hlt => lt_irrefl _ (e ▸ hlt), fun n => le_antisymm h.2 (not_lt.mp n)⟩
  have quot : ∀ f g h : valuationSubalgebra hw, w (h : Ω) = 1 → (f : Ω) = g / h → ρ f = ρ g / ρ h := by
    intro f g h h1 hf
    have hh0 : (h : Ω) ≠ 0 := fun h0 => by simp [h0] at h1
    have : f * h = g := Subtype.ext (by simp [hf, div_mul_cancel₀ _ hh0])
    rw [eq_div_iff ((unit h).1 h1), ← map_mul, this]
  constructor
  · intro ha
    rw [mem_adjoin_iff_div] at ha
    obtain ⟨r, hr, t, ht, rfl⟩ := ha
    rw [← hmapρ] at hr ht
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨h, hh, rfl⟩ := Subalgebra.mem_map.mp ht
    by_cases h0 : ρ h = 0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    have h1 : w (h : Ω) = 1 := (unit h).2 h0
    have hf : (g : Ω) / h ∈ valuationSubalgebra hw := by
      show w ((g : Ω) / h) ≤ 1
      rw [map_div₀, h1, div_one]; exact g.2
    refine ⟨⟨_, hf⟩, ⟨g, ?_, h, ?_, h1, rfl⟩, quot ⟨_, hf⟩ g h h1 rfl⟩
    · rw [← hmap]; exact Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩
    · rw [← hmap]; exact Subalgebra.mem_map.mpr ⟨h, hh, rfl⟩
  · rintro ⟨f, ⟨g, hg, h, hh, h1, hf⟩, rfl⟩
    rw [← hmap] at hg hh
    obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.mp hg
    obtain ⟨h', hh', rfl⟩ := Subalgebra.mem_map.mp hh
    rw [quot f g' h' h1 hf]
    have mem : ∀ z ∈ Algebra.adjoin k s, ρ z ∈ IntermediateField.adjoin k (ρ '' s) := fun z hz =>
      IntermediateField.algebra_adjoin_le_adjoin k _
        (by rw [← hmapρ]; exact Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩)
    exact div_mem (mem g' hg') (mem h' hh')
theorem residueSeparableOver_iff {R : Subalgebra k Ω} (hR : R ≤ valuationSubalgebra hw) {m : ℕ} (W : Fin m → valuationSubalgebra hw) :
    ResidueSeparableOver w R (fun l => (W l : Ω)) ↔ ∀ f (hf : f ∈ R),
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => ρ (W l))) (ρ ⟨f, hR hf⟩) := by
  set ψ : MvPolynomial (Fin m) k →+* κ := (MvPolynomial.aeval fun l => ρ (W l)).toRingHom with hψ
  set L := IntermediateField.adjoin k (Set.range fun l => ρ (W l)) with hL
  have hcρ : (ρ : valuationSubalgebra hw →+* κ).comp (MvPolynomial.aeval (R := k) W).toRingHom = ψ := by
    rw [hψ, ← MvPolynomial.comp_aeval]; rfl
  have hcv : ((valuationSubalgebra hw).val : valuationSubalgebra hw →+* Ω).comp (MvPolynomial.aeval (R := k) W).toRingHom =
      (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom :=
    congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval W (valuationSubalgebra hw).val)
  have unit : ∀ h : valuationSubalgebra hw, w (h : Ω) = 1 ↔ ρ h ≠ 0 := fun h => by
    rw [Ne, hρ]
    exact ⟨fun e hlt => lt_irrefl _ (e ▸ hlt), fun n => le_antisymm h.2 (not_lt.mp n)⟩
  have key : ∀ f (hf : f ∈ R), (∃ G : (MvPolynomial (Fin m) k)[X],
      w ((G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval f) < 1 ∧
      w ((derivative (G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom)).eval f) = 1) ↔
      ∃ G : (MvPolynomial (Fin m) k)[X], (G.map ψ).eval (ρ ⟨f, hR hf⟩) = 0 ∧
        (derivative (G.map ψ)).eval (ρ ⟨f, hR hf⟩) ≠ 0 := by
    intro f hf
    refine exists_congr fun G => ?_
    set f' : valuationSubalgebra hw := ⟨f, hR hf⟩
    have e1 : ∀ H : (MvPolynomial (Fin m) k)[X],
        (H.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval f =
          (((H.map (MvPolynomial.aeval (R := k) W).toRingHom).eval f' : valuationSubalgebra hw) : Ω) := fun H => by
      rw [← hcv]; exact (ResidueExtension.apply_eval_map H _ ((valuationSubalgebra hw).val : valuationSubalgebra hw →+* Ω) f').symm
    have e2 : ∀ H : (MvPolynomial (Fin m) k)[X],
        (H.map ψ).eval (ρ f') = ρ ((H.map (MvPolynomial.aeval (R := k) W).toRingHom).eval f') := fun H => by
      rw [← hcρ]; exact (ResidueExtension.apply_eval_map H _ (ρ : valuationSubalgebra hw →+* κ) f').symm
    rw [derivative_map, derivative_map, e1, e1, e2, e2, hρ, ← unit]
  unfold ResidueSeparableOver
  refine forall₂_congr fun f hf => (key f hf).trans ?_
  constructor
  · rintro ⟨G, h0, h1⟩
    have hlift : G.map ψ ∈ Polynomial.lifts (algebraMap L κ) := by
      rw [lifts_iff_coeff_lifts]; intro n
      rw [coeff_map]
      have : ψ (G.coeff n) ∈ Algebra.adjoin k (Set.range fun l => ρ (W l)) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
      exact ⟨⟨_, IntermediateField.algebra_adjoin_le_adjoin k _ this⟩, rfl⟩
    obtain ⟨qL, hqL⟩ := (mem_lifts _).1 hlift
    apply ResidueExtension.isSeparable_of_aeval_derivative_ne_zero qL
    · rw [← eval_map_algebraMap, hqL]; exact h0
    · rw [← eval_map_algebraMap, ← derivative_map, hqL]; exact h1
  · intro hsep
    obtain ⟨d, hd, hd0, hdc⟩ := ResidueExtension.exists_mul_coeff_mem_adjoin _ (minpoly L (ρ ⟨f, hR hf⟩))
    have hlift : C d * (minpoly L (ρ ⟨f, hR hf⟩)).map (algebraMap L κ) ∈ lifts ψ := by
      rw [lifts_iff_coeff_lifts]; intro n
      rw [coeff_C_mul, coeff_map]
      have := hdc n
      rw [Algebra.adjoin_range_eq_range_aeval] at this
      obtain ⟨P, hP⟩ := this
      exact ⟨P, hP⟩
    obtain ⟨G, hG⟩ := (mem_lifts _).1 hlift
    refine ⟨G, ?_, ?_⟩
    · rw [hG, eval_mul, eval_C, eval_map_algebraMap, minpoly.aeval, mul_zero]
    · rw [hG, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C, derivative_map,
        eval_map_algebraMap]
      exact mul_ne_zero hd0 (Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval _ _))
end

theorem multiplicativelyIndependentValues_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  simp only [Desingularization.MultiplicativelyIndependentValues, Desingularization.restrict, Valuation.comap_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i => ?_, h2⟩
  · exact fun h => h1 i (Subtype.ext h)
  · exact fun h => h1 i (by simp [h])
theorem algebraicIndependentResidues_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W ↔ Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) := by
  have key : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : K) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P := fun P =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval W K.val) P
  simp only [Desingularization.AlgebraicIndependentResidues, Desingularization.restrict, Valuation.comap_apply]
  constructor
  · intro h P hP; rw [← key]; exact h P hP
  · intro h P hP; have := h P hP; rw [← key] at this; exact this

namespace ResidueExtension
theorem multiplicativelyIndependentValues_fin_zero {K : Type u} [Field K] (v : Valuation K ℝ≥0) : Desingularization.MultiplicativelyIndependentValues v (Fin.elim0 : Fin 0 → K) :=
  ⟨fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩
theorem algebraicIndependentResidues_fin_zero {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
    (hv : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) : Desingularization.AlgebraicIndependentResidues k v (Fin.elim0 : Fin 0 → K) := by
  intro P hP
  rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.aeval_C]
  refine hv _ fun h => hP ?_
  rw [MvPolynomial.eq_C_of_isEmpty P, h, map_zero]
theorem restrict_algebraMap_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (K : IntermediateField k Ω) :
    ∀ c : k, c ≠ 0 → Desingularization.restrict w K (algebraMap k K c) = 1 := fun c hc => hw c hc
end ResidueExtension
open Desingularization.LogResolution.LocalMonomialization.ResidueExtension

theorem le_rationalRank (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} {x : Fin m → Ω}
    (hx : ∀ i, x i ∈ K) (h : Desingularization.MultiplicativelyIndependentValues w x) : m ≤ Desingularization.rationalRank (Desingularization.restrict w K) := by
  obtain ⟨hb, -, -⟩ := hA K hK hw
  exact le_csSup hb ⟨fun i => ⟨x i, hx i⟩, (multiplicativelyIndependentValues_restrict_iff _).2 h⟩
theorem le_residueTrdeg (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} {W : Fin m → Ω}
    (hW : ∀ i, W i ∈ K) (h : Desingularization.AlgebraicIndependentResidues k w W) : m ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) := by
  obtain ⟨-, hb, -⟩ := hA K hK hw
  exact le_csSup hb ⟨fun i => ⟨W i, hW i⟩, (algebraicIndependentResidues_restrict_iff _).2 h⟩
theorem exists_multiplicativelyIndependentValues (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) :
    ∃ x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω, (∀ i, x i ∈ K ∧ w (x i) < 1) ∧ Desingularization.MultiplicativelyIndependentValues w x := by
  classical
  obtain ⟨hb, -, -⟩ := hA K hK hw
  obtain ⟨x, hx⟩ : Desingularization.rationalRank (Desingularization.restrict w K) ∈ {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} :=
    Nat.sSup_mem ⟨0, Fin.elim0, multiplicativelyIndependentValues_fin_zero _⟩ hb
  rw [multiplicativelyIndependentValues_restrict_iff] at hx
  have ne1 : ∀ i, w (x i : Ω) ≠ 1 := by
    intro i h
    have := hx.2 (Pi.single i 1) (by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [h])
    simpa using congrFun this i
  refine ⟨fun i => if w (x i : Ω) < 1 then (x i : Ω) else (x i : Ω)⁻¹, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact (x i).2
    · exact inv_mem (x i).2
  · dsimp only; split_ifs with h
    · exact h
    · rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.mp h) (ne1 i).symm)
  · intro i; dsimp only; split_ifs
    · exact hx.1 i
    · exact inv_ne_zero (hx.1 i)
  · intro a ha
    have hε := hx.2 (fun i => if w (x i : Ω) < 1 then a i else -a i) (by
      refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) ha
      dsimp only; split_ifs <;> simp [map_inv₀, inv_zpow'])
    funext i
    have := congrFun hε i
    simp only [Pi.zero_apply] at this ⊢
    split_ifs at this <;> omega
theorem exists_algebraicIndependentResidues (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) :
    ∃ W : Fin (Desingularization.residueTrdeg k (Desingularization.restrict w K)) → Ω, (∀ i, W i ∈ K) ∧ Desingularization.AlgebraicIndependentResidues k w W := by
  obtain ⟨-, hb, -⟩ := hA K hK hw
  obtain ⟨W, hW⟩ : Desingularization.residueTrdeg k (Desingularization.restrict w K) ∈ {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W} :=
    Nat.sSup_mem ⟨0, Fin.elim0, algebraicIndependentResidues_fin_zero _ (restrict_algebraMap_eq_one hw K)⟩ hb
  exact ⟨fun i => W i, fun i => (W i).2, (algebraicIndependentResidues_restrict_iff W).1 hW⟩
theorem rationalRank_le_and_residueTrdeg_le (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {l K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) (h : l ≤ K) :
    Desingularization.rationalRank (Desingularization.restrict w l) ≤ Desingularization.rationalRank (Desingularization.restrict w K) ∧ Desingularization.residueTrdeg k (Desingularization.restrict w l) ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) := by
  obtain ⟨hb1, hb2, -⟩ := hA K hK hw
  constructor
  · refine csSup_le_csSup hb1 ⟨0, Fin.elim0, multiplicativelyIndependentValues_fin_zero _⟩ ?_
    rintro m ⟨x, hx⟩
    exact ⟨fun i => ⟨x i, h (x i).2⟩, (multiplicativelyIndependentValues_restrict_iff _).2 ((multiplicativelyIndependentValues_restrict_iff x).1 hx)⟩
  · refine csSup_le_csSup hb2 ⟨0, Fin.elim0, algebraicIndependentResidues_fin_zero _ (restrict_algebraMap_eq_one hw l)⟩ ?_
    rintro m ⟨W, hW⟩
    exact ⟨fun i => ⟨W i, h (W i).2⟩, (algebraicIndependentResidues_restrict_iff _).2 ((algebraicIndependentResidues_restrict_iff W).1 hW)⟩

theorem trdeg_sup_adjoin_of_transcendental {l : IntermediateField k Ω} {T : Ω} (h : Transcendental l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1 := by
  set E := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hE
  have hle : l ≤ E := le_sup_left
  have hT : T ∈ E := (le_sup_right : k⟮T⟯ ≤ E) (mem_adjoin_simple_self k T)
  let _ : Algebra l E := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l E := (faithfulSMul_iff_algebraMap_injective l E).2 (algebraMap l E).injective
  let φ : E →ₐ[l] Ω := { E.val.toRingHom with commutes' := fun _ => rfl }
  have hφ : Function.Injective φ := Subtype.val_injective
  let T' : E := ⟨T, hT⟩
  have hsub : ∀ z ∈ E, z ∈ IntermediateField.adjoin l ({T} : Set Ω) := by
    intro z hz
    have : E ≤ (IntermediateField.adjoin l ({T} : Set Ω)).restrictScalars k := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (IntermediateField.adjoin l ({T} : Set Ω)).algebraMap_mem ⟨x, hx⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact mem_adjoin_simple_self l T
    exact this hz
  have hmap : (Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')).map φ =
      Algebra.adjoin l ({T} : Set Ω) := by
    rw [AlgHom.map_adjoin, Set.range_const, Set.image_singleton]; rfl
  have hbasis : IsTranscendenceBasis l (fun _ : PUnit.{u+1} => T') := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.2 fun ha => h (ha.algHom φ), ⟨fun e => ?_⟩⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hsub e e.2)
    rw [← hmap] at hr hs
    obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases hs0 : s' = 0
    · have : e = 0 := hφ (by rw [map_zero]; show (e : Ω) = 0; rw [hrs, hs0, map_zero, div_zero])
      rw [this]; exact isAlgebraic_zero
    refine ⟨C ⟨s', hs'⟩ * X - C ⟨r', hr'⟩, fun hp => hs0 ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) hp
      have h1 := (by simpa [coeff_C] using this : (⟨s', hs'⟩ : Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')) = 0)
      exact congrArg Subtype.val h1
    · apply hφ
      have hs0' : φ s' ≠ 0 := fun h0 => hs0 (hφ (by rw [h0, map_zero]))
      have he : φ e = φ r' / φ s' := hrs
      simp only [map_sub, map_mul, aeval_X, aeval_C, map_zero]
      show φ s' * φ e - φ r' = 0
      rw [he, mul_div_cancel₀ _ hs0', sub_self]
  rw [← trdeg_add_eq k l (A := E), ← hbasis.cardinalMk_eq_trdeg]
  simp
theorem trdeg_eq_of_isIntegral {l K : IntermediateField k Ω} (hle : l ≤ K) (h : ∀ a ∈ K, IsIntegral l a) :
    Algebra.trdeg k l = Algebra.trdeg k K := by
  let _ : Algebra l K := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l K := (faithfulSMul_iff_algebraMap_injective l K).2 (algebraMap l K).injective
  let φ : K →ₐ[l] Ω := { K.val.toRingHom with commutes' := fun _ => rfl }
  have : Algebra.IsAlgebraic l K :=
    ⟨fun x => ((isIntegral_algHom_iff φ Subtype.val_injective).1 (h x x.2)).isAlgebraic⟩
  rw [← trdeg_add_eq k l (A := K), (trdeg_eq_zero : Algebra.trdeg l K = 0), add_zero]

end Desingularization.LogResolution.LocalMonomialization
