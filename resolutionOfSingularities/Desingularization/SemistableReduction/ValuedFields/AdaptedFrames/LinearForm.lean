import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CompositionIdeal
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LeadingForm
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {M : ℕ} {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*}

lemma exists_repr_pair (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r) (B : Module.Basis ι κ R)
    (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) R) (b : ι) :
    B.repr (pairing φ l G) b = LeadingForm l (comp B b G) := by
  rw [pairing, LeadingForm, Finsupp.sum, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← hs, map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_comp]

lemma linearForm_add (l : (Fin M →₀ ℕ) →₀ κ) (G H : MvPolynomial (Fin M) κ) :
    LeadingForm l (G + H) = LeadingForm l G + LeadingForm l H := by
  simp only [LeadingForm, MvPolynomial.coeff_add_apply, mul_add]; exact Finsupp.sum_add

lemma isLinearMap_linearForm (l : (Fin M →₀ ℕ) →₀ κ) {m : ℕ} (e : Fin m → κ) (y : Fin m → MvPolynomial (Fin M) κ) :
    LeadingForm l (∑ j, C (e j) * y j) = ∑ j, e j * LeadingForm l (y j) := by
  simp only [LeadingForm, Finsupp.sum, coeff_sum, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

lemma degree_restrict {N w : ℕ} {G : MvPolynomial (Fin M) κ} (h : G ∈ restrictSupport κ (Swapped (M := M) N w)) :
    G ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ N} :=
  (restrictSupport_mono κ (fun s (hs : s ∈ Swapped (M := M) N w) => hs.1)) h

lemma comp_eq_of_weight_lt {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : CoordinateFrame I Cb) (l : Fin F.m → (Fin M →₀ ℕ) →₀ κ)
    (hl1 : ∀ i, ∀ G ∈ I, G.totalDegree ≤ F.N → LeadingForm (l i) G = 0)
    (hl2 : ∀ i j, LeadingForm (l i) (F.y j) = if j = i then 1 else 0)
    (φ₁ φ₂ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ₁ c * r) (B : Module.Basis ι κ R)
    {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g) (i : Fin F.m)
    (H2 : substitution g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set (MvPolynomial (Fin M) κ))))
    (b : ι) : ∃ e : Fin F.m → κ, (∀ i', i < i' → e i' = 0) ∧ e i = B.repr (Degrees g (F.α i)) b ∧
      comp B b (substitution g (map φ₂ (F.y i))) - ∑ i', C (e i') * F.y i' ∈ I ∧
      ∀ i', LeadingForm (l i') (comp B b (substitution g (map φ₂ (F.y i)))) = e i' := by
  classical
  set z := substitution g (map φ₂ (F.y i)) with hz
  set w := comp B b z
  have hw : w ∈ Cb := comp_mem_span φ₁ hs B b (Subalgebra.toSubmodule Cb) H2
  set c := B.repr (Degrees g (F.α i)) b
  have hlead := weight_lt_leading φ₂ hg (F.deg i) (F.lead i)
  have hmono : map φ₁ (monomial (F.α i) (1 : κ)) = monomial (F.α i) 1 := by
    rw [map_monomial, φ₁.map_one]
  have hcz : comp B b (z - C (Degrees g (F.α i)) * monomial (F.α i) 1) = w - c • monomial (F.α i) 1 := by
    rw [map_sub, ← hmono, comp_C_mul_map φ₁ hs]
  set V := w - c • F.y i
  have hV : V ∈ restrictSupport κ (Swapped (M := M) F.N (weight F.N (F.α i))) := by
    have : V = (w - c • monomial (F.α i) 1) - c • (F.y i - monomial (F.α i) 1) := by
      simp only [V, smul_sub]; ring
    rw [this, ← hcz]
    refine sub_mem ?_ (Submodule.smul_mem _ _ (weight_lt_iff.mp (F.lead i)))
    rw [mem_restrictSupport_iff]
    exact fun γ hγ => (weight_lt_iff.mp hlead) (support_comp B b _ (Finset.mem_coe.mp hγ))
  have hVC : V ∈ Cb := Cb.sub_mem hw (Cb.smul_mem (F.mem i) c)
  obtain ⟨c', hc'0, hc'I⟩ := F.span V hVC _ (weight_lt_iff.mpr hV)
  set e : Fin F.m → κ := fun i' => c' i' + if i' = i then c else 0
  have hsum : ∑ i', C (e i') * F.y i' = ∑ i', C (c' i') * F.y i' + c • F.y i := by
    simp only [e, C_add, add_mul, Finset.sum_add_distrib, smul_eq_C_mul]
    congr 1
    simp only [apply_ite C, C_0, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdiff : w - ∑ i', C (e i') * F.y i' = V - ∑ i', C (c' i') * F.y i' := by
    rw [hsum]; simp only [V]; ring
  have hI : w - ∑ i', C (e i') * F.y i' ∈ I := by rw [hdiff]; exact hc'I
  have hdeg : (w - ∑ i', C (e i') * F.y i').totalDegree ≤ F.N := by
    rw [hdiff]
    have h1 : V - ∑ i', C (c' i') * F.y i' ∈ restrictSupport κ {s : Fin M →₀ ℕ | s.degree ≤ F.N} := by
      refine sub_mem (degree_restrict hV) (sum_mem fun j _ => ?_)
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (degree_restrict (weight_lt_Y F (Nat.lt_succ_self _)))
    exact totalDegree_le_iff.mpr fun s hs => h1 (Finset.mem_coe.mpr hs)
  refine ⟨e, fun i' hi' => ?_, ?_, hI, fun i' => ?_⟩
  · simp only [e, hc'0 i' (F.mono hi').le, zero_add, if_neg (ne_of_gt hi')]
  · simp only [e, hc'0 i le_rfl, zero_add, if_true]
  · have : w = (w - ∑ i', C (e i') * F.y i') + ∑ i', C (e i') * F.y i' := by ring
    rw [this, linearForm_add, hl1 i' _ hI hdeg, isLinearMap_linearForm, zero_add]
    simp only [hl2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition
