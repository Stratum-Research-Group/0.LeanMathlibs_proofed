import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.IntegralityAndSpans
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.GaussRing
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.GaussRings.GaussRingNormality
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
open MvPolynomial

section
variable {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {n : ℕ} {K : Type u} [Field K] [Algebra C K] (t : Fin n → K)

theorem mem_span_polynomialRing_inv_aeval_mul [DecidableEq K] (hti : AlgebraicIndependent C t) (b : Finset K)
    (hbli : ∀ g : K → gaussRing vC t, ∑ m ∈ b, g m • m = 0 → ∀ m ∈ b, g m = 0)
    (g' : MvPolynomial (Fin n) vC.integer) (hg' : mapIntegerToResidueField vC n g' ≠ 0) {x : K}
    (h1 : x ∈ Submodule.span (gaussRing vC t) (b : Set K))
    (h2 : aeval t g' * x ∈ Submodule.span (Algebra.adjoin C (Set.range t)) (b : Set K)) :
    x ∈ Submodule.span (polynomialRing vC t) ((b.image (fun m => (aeval t g')⁻¹ * m) : Finset K) : Set K) := by
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 h1
  obtain ⟨h, -, hh⟩ := Submodule.mem_span_finset.1 h2
  have hg0 := aeval_ne_zero_of_mapIntegerToResidueField_ne_zero vC t hti g' hg'
  have hgO : aeval t g' ∈ gaussRing vC t := polynomialRing_le_gaussRing t ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨g', rfl⟩)
  have hk : ∀ m, aeval t g' * (f m : K) - (h m : K) ∈ IntermediateField.adjoin C (Set.range t) := fun m =>
    sub_mem (mul_mem (mem_fieldAdjoin_of_mem_gaussRing t hgO) (mem_fieldAdjoin_of_mem_gaussRing t (f m).2))
      (IntermediateField.algebra_adjoin_le_adjoin C _ (h m).2)
  have hz := linearIndependent_fieldAdjoin_of_gaussRing vC t b hbli (fun m => ⟨_, hk m⟩) (by
    have : ∀ m, (⟨_, hk m⟩ : IntermediateField.adjoin C (Set.range t)) • m = aeval t g' * (f m • m) - h m • m := fun m => by
      show (aeval t g' * (f m : K) - (h m : K)) * m = aeval t g' * ((f m : K) * m) - (h m : K) * m
      ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hh, sub_self])
  have hP : ∀ m ∈ b, aeval t g' * (f m : K) ∈ polynomialRing vC t := fun m hm => by
    have e : aeval t g' * (f m : K) = h m := sub_eq_zero.1 (congrArg Subtype.val (hz m hm))
    obtain ⟨Y, hY⟩ := (mem_algebraAdjoin_iff_exists_aeval t _).1 (h m).2
    exact mem_polynomialRing_of_mem_gaussRing_of_aeval_eq t hti (mul_mem hgO (f m).2) Y (hY.trans e.symm)
  rw [← hf]
  refine Submodule.sum_mem _ fun m hm => ?_
  have e : f m • m = (aeval t g' * (f m : K)) * ((aeval t g')⁻¹ * m) := by
    rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
  rw [e]
  exact mul_mem_span_of_mem_subalgebra _ _ (hP m hm) (Submodule.subset_span (by exact_mod_cast Finset.mem_image_of_mem _ hm))

theorem exists_finset_isIntegral_iff_mem_span_polynomialRing [DecidableEq K] (hCOH : FinitePresentationOfFiniteTorsionFreeMvPolynomial.{u}) (hti : AlgebraicIndependent C t) (b : Finset K)
    (g' : MvPolynomial (Fin n) vC.integer) (hg' : mapIntegerToResidueField vC n g' ≠ 0)
    (hb : ∀ m ∈ b, IsIntegral (gaussRing vC t) m)
    (hsub : ∀ x, IsIntegral (polynomialRing vC t) x →
      x ∈ Submodule.span (polynomialRing vC t) ((b.image (fun m => (aeval t g')⁻¹ * m) : Finset K) : Set K)) :
    ∃ s : Finset K, ∀ x : K, IsIntegral (polynomialRing vC t) x ↔ x ∈ Submodule.span (polynomialRing vC t) (s : Set K) := by
  letI : Algebra (MvPolynomial (Fin n) vC.integer) K :=
    (aeval t : MvPolynomial (Fin n) vC.integer →ₐ[vC.integer] K).toRingHom.toAlgebra
  have iT : IsScalarTower vC.integer (MvPolynomial (Fin n) vC.integer) K :=
    IsScalarTower.of_algebraMap_eq (fun a => ((aeval t : MvPolynomial (Fin n) vC.integer →ₐ[vC.integer] K).commutes a).symm)
  have hsm : ∀ (r : MvPolynomial (Fin n) vC.integer) (x : K), r • x = aeval t r * x := fun r x => Algebra.smul_def r x
  have hmem : ∀ r : MvPolynomial (Fin n) vC.integer, aeval t r ∈ polynomialRing vC t := fun r => (mem_polynomialRing_iff_exists_aeval t _).2 ⟨r, rfl⟩
  have hRP : ∀ r : MvPolynomial (Fin n) vC.integer, ∃ p : polynomialRing vC t, ∀ x : K, r • x = p • x :=
    fun r => ⟨⟨aeval t r, hmem r⟩, fun x => hsm r x⟩
  have hPR : ∀ p : polynomialRing vC t, ∃ r : MvPolynomial (Fin n) vC.integer, ∀ x : K, p • x = r • x := by
    intro p
    obtain ⟨Q, hQ⟩ := (mem_polynomialRing_iff_exists_aeval t _).1 p.2
    exact ⟨Q, fun x => by rw [hsm, hQ]; rfl⟩
  let N : Submodule (MvPolynomial (Fin n) vC.integer) K :=
    { carrier := {x | IsIntegral (polynomialRing vC t) x}
      add_mem' := fun ha hb => IsIntegral.add ha hb
      zero_mem' := isIntegral_zero
      smul_mem' := fun r x hx => by
        show IsIntegral (polynomialRing vC t) (r • x)
        rw [hsm]
        exact (isIntegral_algebraMap (x := (⟨aeval t r, hmem r⟩ : polynomialRing vC t))).mul hx }
  let M₁ : Submodule (MvPolynomial (Fin n) vC.integer) K :=
    Submodule.span _ ((b.image (fun m => (aeval t g')⁻¹ * m) : Finset K) : Set K)
  have hle : N ≤ M₁ := fun x hx => mem_span_of_forall_smul_eq_smul hPR _ (hsub x hx)
  have hfg : M₁.FG := ⟨_, rfl⟩
  have hM₁ : ∀ m ∈ M₁, IsIntegral (gaussRing vC t) m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x h =>
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (by exact_mod_cast h)
      exact (isIntegral_algebraMap (x := (⟨(aeval t g')⁻¹, inv_aeval_mem_gaussRing t g' hg'⟩ : gaussRing vC t))).mul (hb m hm)
    | zero => exact isIntegral_zero
    | add _ _ _ _ hx hy => exact hx.add hy
    | smul r x _ hx =>
      rw [hsm]
      exact (isIntegral_algebraMap (x := (⟨aeval t r, polynomialRing_le_gaussRing t (hmem r)⟩ : gaussRing vC t))).mul hx
  have hsat : ∀ (a : vC.integer) (m : K), a ≠ 0 → m ∈ M₁ → a • m ∈ N → m ∈ N := by
    intro a m ha hm ham
    have h1 : IsIntegral (Algebra.adjoin C (Set.range t)) (a • m) := isIntegral_algebraAdjoin_of_isIntegral_polynomialRing vC t ham
    have ha' : algebraMap C K (a : C) ≠ 0 := by
      have : (a : C) ≠ 0 := fun h => ha (Subtype.ext h)
      simpa using this
    have e : m = algebraMap C K (a : C)⁻¹ * (a • m) := by
      have : a • m = algebraMap C K (a : C) * m := Algebra.smul_def a m
      rw [this, map_inv₀]; field_simp
    have h2 : IsIntegral (Algebra.adjoin C (Set.range t)) m := by
      rw [e]
      exact (isIntegral_algebraMap (x := (⟨algebraMap C K (a : C)⁻¹, Subalgebra.algebraMap_mem _ _⟩ :
        Algebra.adjoin C (Set.range t)))).mul h1
    exact isIntegral_polynomialRing_of_isIntegral_algebraAdjoin vC t hti h2 (hM₁ m hm)
  obtain ⟨s, hs⟩ := fg_of_le_fg_of_saturated_mvPolynomial_valuationRing hCOH n N M₁ hle hfg hsat
  refine ⟨s, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have : x ∈ Submodule.span (MvPolynomial (Fin n) vC.integer) (s : Set K) := by rw [hs]; exact hx
    exact mem_span_of_forall_smul_eq_smul hRP _ this
  · have := mem_span_of_forall_smul_eq_smul hPR _ hx
    rw [hs] at this
    exact this

end

theorem polynomialRingIntegralClosureFiniteOfGaussRing : PolynomialRingIntegralClosureFiniteOfGaussRing.{u} := by
  intro hCOH C _ vC _ hF hND K _ _ n t ht hK
  classical
  have hti : AlgebraicIndependent C t := ht.1
  obtain ⟨c, hc⟩ := hF K (Algebra.adjoin C (Set.range t)) hK
    (by rw [← Set.Finite.coe_toFinset (Set.finite_range t)]; exact Subalgebra.fg_adjoin_finset _)
  obtain ⟨b₀, hb₀⟩ := hND K n t ht hK
  have iV := valuationRing_gaussRing vC t
  obtain ⟨b, hbs, hbli⟩ := exists_linearIndependent_span_eq_of_dvd_total (A := gaussRing vC t) (M := K)
    (fun a m h => by
      rw [Subalgebra.smul_def, smul_eq_mul] at h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h)
    (fun a b => ValuationRing.dvd_total a b) b₀
  have hb : ∀ x, IsIntegral (gaussRing vC t) x ↔ x ∈ Submodule.span (gaussRing vC t) (b : Set K) :=
    fun x => by rw [hbs]; exact hb₀ x
  have hD : ∀ z ∈ c, ∃ G : MvPolynomial (Fin n) vC.integer, mapIntegerToResidueField vC n G ≠ 0 ∧
      aeval t G * z ∈ Submodule.span (Algebra.adjoin C (Set.range t)) (b : Set K) :=
    fun z hz => exists_aeval_mul_mem_span_algebraAdjoin_of_isIntegral vC t hti b (fun x hx => (hb x).1 hx) ((hc z).2 (Submodule.subset_span hz))
  choose! G hG1 hG2 using hD
  have hg' : mapIntegerToResidueField vC n (∏ z ∈ c, G z) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 hG1
  have hgc : ∀ x ∈ Submodule.span (Algebra.adjoin C (Set.range t)) (c : Set K),
      aeval t (∏ z ∈ c, G z) * x ∈ Submodule.span (Algebra.adjoin C (Set.range t)) (b : Set K) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      have hz' : z ∈ c := by exact_mod_cast hz
      rw [← Finset.mul_prod_erase c G hz', map_mul, mul_comm (aeval t (G z)), mul_assoc]
      exact mul_mem_span_of_mem_subalgebra _ _ (mem_algebraAdjoin_of_mem_polynomialRing vC t ((mem_polynomialRing_iff_exists_aeval t _).2 ⟨_, rfl⟩)) (hG2 z hz')
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  refine exists_finset_isIntegral_iff_mem_span_polynomialRing vC t hCOH hti b (∏ z ∈ c, G z) hg' (fun m hm => (hb m).2 (Submodule.subset_span hm)) ?_
  intro x hx
  exact mem_span_polynomialRing_inv_aeval_mul vC t hti b hbli _ hg' ((hb x).1 (isIntegral_gaussRing_of_isIntegral_polynomialRing vC t hx))
    (hgc x ((hc x).1 (isIntegral_algebraAdjoin_of_isIntegral_polynomialRing vC t hx)))

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
