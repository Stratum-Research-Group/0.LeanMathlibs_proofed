import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ResidueIndependence.RationalRankResidueTrdeg
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' {a b} ha hb := by
    show w (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := c.2

theorem exists_residue_algHom :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra (groundValuationRing k w) κ) (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ),
      Function.Surjective ρ ∧ ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1 := by
  classical
  let I : Ideal ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) :=
    { carrier := {f | w (f : Ω) < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show w ((c : Ω) * x) < 1
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (by positivity) hx }
  have hI : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_, fun J x hIdealLe hx hxJ => ?_⟩
    · have : w ((1 : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) < 1 := h
      simp at this
    · have h1 : w (x : Ω) = 1 := le_antisymm x.2 (not_lt.mp hx)
      have hx0 : (x : Ω) ≠ 0 := fun h0 => by simp [h0] at h1
      have hinv : (x : Ω)⁻¹ ∈ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := by
        show w (x : Ω)⁻¹ ≤ 1
        rw [map_inv₀, h1, inv_one]
      have : (⟨(x : Ω)⁻¹, hinv⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
      rw [← this]; exact J.mul_mem_left _ hxJ
  let _ : Field ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) ⧸ I) := Ideal.Quotient.field I
  refine ⟨(valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ (groundValuationRing k w) I,
    Ideal.Quotient.mkₐ_surjective (groundValuationRing k w) I, fun f => ?_⟩
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem ResidueIndependence.valuation_eq_one {m : ℕ} {W : Fin m → Ω} (h : ResiduesAlgebraicIndependent k w W) (l : Fin m) : w (W l) = 1 := by
  classical
  have := h (MvPolynomial.X l) (fun d => by
      rw [MvPolynomial.coeff_X]; split_ifs <;> simp [Valuation.comap_apply])
    ⟨Finsupp.single l 1, by simp [MvPolynomial.coeff_X, Valuation.comap_apply]⟩
  simpa using this

namespace ResidueSeparability
theorem map_eval_map {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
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
end ResidueSeparability

section
variable {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ) (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1)
include ρ hρ

theorem algebraMap_ne_zero_iff (c : groundValuationRing k w) : algebraMap (groundValuationRing k w) κ c ≠ 0 ↔ w (algebraMap k Ω (c : k)) = 1 := by
  have e : algebraMap (groundValuationRing k w) κ c = ρ (algebraMap (groundValuationRing k w) (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) c) := (ρ.commutes c).symm
  rw [e, Ne, hρ]
  exact ⟨fun h => le_antisymm c.2 (not_lt.mp h), fun h h' => by
    have : w (algebraMap k Ω (c : k)) < 1 := h'
    rw [h] at this; exact lt_irrefl _ this⟩

noncomputable def baseResidueField : Subfield κ :=
  { (algebraMap (groundValuationRing k w) κ).range with
    inv_mem' := by
      rintro _ ⟨c, rfl⟩
      by_cases h0 : algebraMap (groundValuationRing k w) κ c = 0
      · rw [h0, inv_zero]; exact ⟨0, map_zero _⟩
      have hc : w (algebraMap k Ω (c : k)) = 1 := (algebraMap_ne_zero_iff ρ hρ c).1 h0
      have hc0 : (c : k) ≠ 0 := by
        intro h; rw [h, map_zero, map_zero] at hc; exact zero_ne_one hc
      have hi : w (algebraMap k Ω (c : k)⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, hc, inv_one]
      refine ⟨⟨(c : k)⁻¹, hi⟩, ?_⟩
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      have : (⟨(c : k)⁻¹, hi⟩ : groundValuationRing k w) * c = 1 := Subtype.ext (inv_mul_cancel₀ hc0)
      rw [this, map_one] }

noncomputable def baseResidueMap : groundValuationRing k w →+* baseResidueField ρ hρ := (algebraMap (groundValuationRing k w) κ).codRestrict (baseResidueField ρ hρ) (fun c => ⟨c, rfl⟩)

theorem residuesAlgebraicIndependent_iff {m : ℕ} (W : Fin m → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) :
    ResiduesAlgebraicIndependent k w (fun l => (W l : Ω)) ↔ AlgebraicIndependent (baseResidueField ρ hρ) (fun l => ρ (W l)) := by
  classical
  have hsurj : Function.Surjective (baseResidueMap ρ hρ) := by
    rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩
  have hcomp : (algebraMap (baseResidueField ρ hρ) κ).comp (baseResidueMap ρ hρ) = algebraMap (groundValuationRing k w) κ := by
    ext c; rfl
  have K1 : ∀ P : MvPolynomial (Fin m) (groundValuationRing k w), MvPolynomial.aeval (fun l => ρ (W l)) (MvPolynomial.map (baseResidueMap ρ hρ) P) =
      ρ (MvPolynomial.aeval W P) := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval W ρ) P).symm
  have K2 : ∀ P : MvPolynomial (Fin m) (groundValuationRing k w), ((MvPolynomial.aeval W P : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) =
      MvPolynomial.aeval (fun l => (W l : Ω)) (MvPolynomial.map (algebraMap (groundValuationRing k w) k) P) := fun P => by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval W (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).val) P)
  have F : ∀ c : groundValuationRing k w, baseResidueMap ρ hρ c ≠ 0 ↔ w (algebraMap k Ω (c : k)) = 1 := fun c => by
    rw [← algebraMap_ne_zero_iff ρ hρ c, Ne, Ne, not_iff_not]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have G : ∀ P : MvPolynomial (Fin m) (groundValuationRing k w), ρ (MvPolynomial.aeval W P) ≠ 0 ↔
      w ((MvPolynomial.aeval W P : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) = 1 := fun P => by
    rw [Ne, hρ]
    exact ⟨fun h => le_antisymm (MvPolynomial.aeval W P).2 (not_lt.mp h), fun h h' => by rw [h] at h'; exact lt_irrefl _ h'⟩
  rw [algebraicIndependent_iff]
  constructor
  · intro h p hp
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ hsurj p
    by_contra hne
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
    rw [MvPolynomial.coeff_map] at hd
    have h1 := h (MvPolynomial.map (algebraMap (groundValuationRing k w) k) P)
      (fun d' => by rw [MvPolynomial.coeff_map]; exact (MvPolynomial.coeff d' P).2)
      ⟨d, by rw [MvPolynomial.coeff_map]; exact (F _).1 hd⟩
    rw [← K2, ← G, ← K1] at h1
    exact h1 hp
  · intro h Pk hle ⟨d, hd⟩
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin m) (groundValuationRing k w), MvPolynomial.map (algebraMap (groundValuationRing k w) k) P = Pk := by
      refine ⟨∑ d' ∈ Pk.support, MvPolynomial.monomial d' ⟨Pk.coeff d', hle d'⟩, ?_⟩
      ext d'
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d' (fun b _ hb => if_neg hb) (fun hn => by rw [if_pos rfl]; exact Subtype.ext (MvPolynomial.notMem_support_iff.1 hn))]
      rw [if_pos rfl]; rfl
    subst hP
    rw [← K2, ← G, ← K1]
    intro h0
    have := h _ h0
    have hd' : baseResidueMap ρ hρ (MvPolynomial.coeff d P) ≠ 0 := (F _).2 (by rwa [MvPolynomial.coeff_map] at hd)
    exact hd' (by rw [← MvPolynomial.coeff_map, this, MvPolynomial.coeff_zero_apply])

theorem mem_adjoin_baseResidueField_iff (S : Set κ) (x : κ) : x ∈ Algebra.adjoin (baseResidueField ρ hρ) S ↔ x ∈ Algebra.adjoin (groundValuationRing k w) S := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r =>
      obtain ⟨c, hc⟩ := r.2
      show (r : κ) ∈ _
      rw [← hc]; exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c =>
      exact Subalgebra.algebraMap_mem (Algebra.adjoin (baseResidueField ρ hρ) S) (⟨_, c, rfl⟩ : baseResidueField ρ hρ)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_intermediateField_adjoin_residue_iff (s : Set (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) (a : κ) :
    a ∈ IntermediateField.adjoin (baseResidueField ρ hρ) (ρ '' s) ↔
      ∃ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), (f : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Subtype.val '' s)) ∧ ρ f = a := by
  have hmap : (Algebra.adjoin (groundValuationRing k w) s).map (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).val =
      Algebra.adjoin (groundValuationRing k w) (Subtype.val '' s) := AlgHom.map_adjoin _ _
  have hmapρ : (Algebra.adjoin (groundValuationRing k w) s).map ρ = Algebra.adjoin (groundValuationRing k w) (ρ '' s) := AlgHom.map_adjoin _ _
  have unit : ∀ h : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), w (h : Ω) = 1 ↔ ρ h ≠ 0 := fun h => by
    rw [Ne, hρ]
    exact ⟨fun e hlt => lt_irrefl _ (e ▸ hlt), fun n => le_antisymm h.2 (not_lt.mp n)⟩
  have quot : ∀ f g h : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), w (h : Ω) = 1 → (f : Ω) = g / h → ρ f = ρ g / ρ h := by
    intro f g h h1 hf
    have hh0 : (h : Ω) ≠ 0 := fun h0 => by simp [h0] at h1
    have : f * h = g := Subtype.ext (by simp [hf, div_mul_cancel₀ _ hh0])
    rw [eq_div_iff ((unit h).1 h1), ← map_mul, this]
  constructor
  · intro ha
    rw [mem_adjoin_iff_div] at ha
    obtain ⟨r, hr, t, ht, rfl⟩ := ha
    rw [mem_adjoin_baseResidueField_iff, ← hmapρ] at hr ht
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨h, hh, rfl⟩ := Subalgebra.mem_map.mp ht
    by_cases h0 : ρ h = 0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    have h1 : w (h : Ω) = 1 := (unit h).2 h0
    have hf : (g : Ω) / h ∈ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := by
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
    have mem : ∀ z ∈ Algebra.adjoin (groundValuationRing k w) s, ρ z ∈ IntermediateField.adjoin (baseResidueField ρ hρ) (ρ '' s) := fun z hz =>
      IntermediateField.algebra_adjoin_le_adjoin (baseResidueField ρ hρ) _
        ((mem_adjoin_baseResidueField_iff ρ hρ _ _).2 (by rw [← hmapρ]; exact Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩))
    exact div_mem (mem g' hg') (mem h' hh')

theorem perfectField_baseResidueField [IsAlgClosed k] : PerfectField (baseResidueField ρ hρ) := by
  have := ringExpChar.expChar (baseResidueField ρ hρ)
  have hp : 0 < ringExpChar (baseResidueField ρ hρ) := expChar_pos (baseResidueField ρ hρ) _
  have : PerfectRing (baseResidueField ρ hρ) (ringExpChar (baseResidueField ρ hρ)) := PerfectRing.ofSurjective _ _ (by
    rintro ⟨_, c, rfl⟩
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hp
    have h' : w (algebraMap k Ω d) ^ ringExpChar (baseResidueField ρ hρ) ≤ 1 := by
      rw [← map_pow, ← map_pow, hd]; exact c.2
    have hd1 : w (algebraMap k Ω d) ≤ 1 := by
      by_contra hne
      exact absurd h' (not_le.2 (one_lt_pow₀ (not_le.1 hne) hp.ne'))
    refine ⟨⟨_, ⟨d, hd1⟩, rfl⟩, ?_⟩
    rw [frobenius_def]
    apply Subtype.ext
    show (algebraMap (groundValuationRing k w) κ ⟨d, hd1⟩) ^ ringExpChar (baseResidueField ρ hρ) = algebraMap (groundValuationRing k w) κ c
    rw [← map_pow]
    congr 1
    exact Subtype.ext (by simpa using hd))
  exact PerfectRing.toPerfectField _ (ringExpChar (baseResidueField ρ hρ))

theorem residueSeparableOver_iff {R : Subalgebra (groundValuationRing k w) Ω} (hR : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) {m : ℕ} (W : Fin m → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) :
    ResidueSeparableOver w R (fun l => (W l : Ω)) ↔ ∀ f (hf : f ∈ R),
      IsSeparable (IntermediateField.adjoin (baseResidueField ρ hρ) (Set.range fun l => ρ (W l))) (ρ ⟨f, hR hf⟩) := by
  set ψ : MvPolynomial (Fin m) (groundValuationRing k w) →+* κ := (MvPolynomial.aeval fun l => ρ (W l)).toRingHom with hψ
  set L := IntermediateField.adjoin (baseResidueField ρ hρ) (Set.range fun l => ρ (W l)) with hL
  have hcρ : (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ).comp (MvPolynomial.aeval (R := groundValuationRing k w) W).toRingHom = ψ := by
    rw [hψ, ← MvPolynomial.comp_aeval]; rfl
  have hcv : (((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)).val : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* Ω).comp (MvPolynomial.aeval (R := groundValuationRing k w) W).toRingHom =
      (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom :=
    congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval W ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)).val)
  have unit : ∀ h : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), w (h : Ω) = 1 ↔ ρ h ≠ 0 := fun h => by
    rw [Ne, hρ]
    exact ⟨fun e hlt => lt_irrefl _ (e ▸ hlt), fun n => le_antisymm h.2 (not_lt.mp n)⟩
  have key : ∀ f (hf : f ∈ R), (∃ G : (MvPolynomial (Fin m) (groundValuationRing k w))[X],
      w ((G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval f) < 1 ∧
      w ((derivative (G.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom)).eval f) = 1) ↔
      ∃ G : (MvPolynomial (Fin m) (groundValuationRing k w))[X], (G.map ψ).eval (ρ ⟨f, hR hf⟩) = 0 ∧
        (derivative (G.map ψ)).eval (ρ ⟨f, hR hf⟩) ≠ 0 := by
    intro f hf
    refine exists_congr fun G => ?_
    set f' : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := ⟨f, hR hf⟩
    have e1 : ∀ H : (MvPolynomial (Fin m) (groundValuationRing k w))[X],
        (H.map (MvPolynomial.aeval fun l => (W l : Ω)).toRingHom).eval f =
          (((H.map (MvPolynomial.aeval (R := groundValuationRing k w) W).toRingHom).eval f' : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) := fun H => by
      rw [← hcv]; exact (ResidueSeparability.map_eval_map H _ (((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)).val : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* Ω) f').symm
    have e2 : ∀ H : (MvPolynomial (Fin m) (groundValuationRing k w))[X],
        (H.map ψ).eval (ρ f') = ρ ((H.map (MvPolynomial.aeval (R := groundValuationRing k w) W).toRingHom).eval f') := fun H => by
      rw [← hcρ]; exact (ResidueSeparability.map_eval_map H _ (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ) f').symm
    rw [derivative_map, derivative_map, e1, e1, e2, e2, hρ, ← unit]
  unfold ResidueSeparableOver
  refine forall₂_congr fun f hf => (key f hf).trans ?_
  constructor
  · rintro ⟨G, h0, h1⟩
    have hlift : G.map ψ ∈ Polynomial.lifts (algebraMap L κ) := by
      rw [lifts_iff_coeff_lifts]; intro n
      rw [coeff_map]
      have : ψ (G.coeff n) ∈ Algebra.adjoin (groundValuationRing k w) (Set.range fun l => ρ (W l)) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
      exact ⟨⟨_, IntermediateField.algebra_adjoin_le_adjoin (baseResidueField ρ hρ) _ ((mem_adjoin_baseResidueField_iff ρ hρ _ _).2 this)⟩, rfl⟩
    obtain ⟨qL, hqL⟩ := (mem_lifts _).1 hlift
    apply ResidueSeparability.isSeparable_of_aeval_derivative_ne_zero qL
    · rw [← eval_map_algebraMap, hqL]; exact h0
    · rw [← eval_map_algebraMap, ← derivative_map, hqL]; exact h1
  · intro hsep
    obtain ⟨d, hd, hd0, hdc⟩ := ResidueSeparability.exists_mul_coeff_mem_adjoin _ (minpoly L (ρ ⟨f, hR hf⟩))
    have hlift : C d * (minpoly L (ρ ⟨f, hR hf⟩)).map (algebraMap L κ) ∈ lifts ψ := by
      rw [lifts_iff_coeff_lifts]; intro n
      rw [coeff_C_mul, coeff_map]
      have := (mem_adjoin_baseResidueField_iff ρ hρ _ _).1 (hdc n)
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

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
