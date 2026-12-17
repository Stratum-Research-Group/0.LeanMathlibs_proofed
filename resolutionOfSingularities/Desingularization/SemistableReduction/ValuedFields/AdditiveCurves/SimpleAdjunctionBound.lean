import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.DerivationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.PerfectFieldSeparable
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_aeval {E : IntermediateField k Ω} {g : Ω} (hg : IsIntegral E g) (P : Polynomial E) :
    IsIntegral E (aeval g P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c =>
    rw [aeval_monomial]; exact (isIntegral_algebraMap).mul (hg.pow n)

theorem valuation_conj_eq (E : IntermediateField k Ω) (hE : HasIsomorphicValueGroup w E) {g : Ω} (hg : IsIntegral E g)
    (P : Polynomial E) {r : Ω} (hr : aeval r (minpoly E g) = 0) :
    w (aeval r P) = w (aeval g P) := by
  apply hE (aeval g P) (aeval r P) (isIntegral_aeval hg P)
  set m := minpoly E (aeval g P)
  have h1 : aeval g (m.comp P) = 0 := by rw [aeval_comp]; exact minpoly.aeval E _
  obtain ⟨R, hR⟩ := minpoly.dvd E g h1
  have h2 : aeval r (m.comp P) = 0 := by rw [hR, map_mul, hr, zero_mul]
  rwa [aeval_comp] at h2

theorem norm_le_of_lagrange_interpolate [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : HasIsomorphicValueGroup w E) (g : Ω)
    (hg : IsSeparable E g) :
    ∃ K : ℝ≥0, ∀ P : Polynomial E, P.natDegree < (minpoly E g).natDegree →
      ∀ j, w (P.coeff j : Ω) ≤ K * w (aeval g P) := by
  classical
  have hint : IsIntegral E g := hg.isIntegral
  set d := (minpoly E g).natDegree
  set f := (minpoly E g).map (algebraMap E Ω) with hf
  set s := f.roots.toFinset
  have hsepf : f.Separable := Polynomial.Separable.map hg
  have hnodup : f.roots.Nodup := nodup_roots hsepf
  have hcard : s.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hf,
      natDegree_map]
  refine ⟨∑ i ∈ s, ∑ j ∈ Finset.range d, w ((Lagrange.basis s id i).coeff j), fun P hP j => ?_⟩
  rcases lt_or_ge j d with hj | hj
  · set P' := P.map (algebraMap E Ω)
    have hdeg : P'.degree < s.card := by
      rw [hcard]
      refine lt_of_le_of_lt (degree_map_le) ?_
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast hP)
    have hI := Lagrange.eq_interpolate (v := id) (s := s) (f := P') (Set.injOn_id _) hdeg
    have hc : (P.coeff j : Ω) = P'.coeff j := by simp [P', coeff_map]
    rw [hc, hI, Lagrange.interpolate_apply, finsetSum_coeff]
    apply Valuation.map_sum_le
    intro i hi
    rw [coeff_C_mul, map_mul]
    have hroot : aeval i (minpoly E g) = 0 := by
      have := (Multiset.mem_toFinset.1 hi)
      rw [mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hint)), IsRoot, eval_map] at this
      rwa [aeval_def]
    have hev : P'.eval (id i) = aeval i P := by simp [P', eval_map, aeval_def]
    rw [hev, valuation_conj_eq E hE hint P hroot, mul_comm]
    gcongr
    calc w ((Lagrange.basis s id i).coeff j)
        ≤ ∑ j ∈ Finset.range d, w ((Lagrange.basis s id i).coeff j) :=
          Finset.single_le_sum (f := fun j => w ((Lagrange.basis s id i).coeff j))
            (fun _ _ => zero_le) (Finset.mem_range.2 hj)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range d,
            w ((Lagrange.basis s id i).coeff j)) (fun _ _ => zero_le) hi
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_le hj)]; simp

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_add_le (x y : Ω) : w (x + y) ≤ w x + w y :=
  (w.map_add _ _).trans (max_le le_self_add le_add_self)

theorem mem_sup_adjoin_simple {F : IntermediateField k Ω} {g : Ω} (hg : IsIntegral F g) {a : Ω}
    (ha : a ∈ F ⊔ k⟮g⟯) : ∃ P : Polynomial F, P.natDegree < (minpoly F g).natDegree ∧ a = aeval g P := by
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at ha
  have ha' : a ∈ (F⟮g⟯).toSubalgebra := ha
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hg.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨P0, rfl⟩ := ha'
  refine ⟨P0 %ₘ minpoly F g, natDegree_modByMonic_lt _ (minpoly.monic hg) (minpoly.ne_one F g), ?_⟩
  exact (aeval_modByMonic_eq_self_of_root (minpoly.aeval F g)).symm

theorem valuation_bound_of_adjoin_simple [IsAlgClosed Ω] {F N : IntermediateField k Ω} (hF : HasIsomorphicValueGroup w F) {g : Ω}
    (hg : IsSeparable F g) (hFN : F ≤ N) (hgN : g ∈ N) (D : Derivation k N Ω) (C : ℝ≥0)
    (hC : ∀ a (ha : a ∈ F), w (D ⟨a, hFN ha⟩) ≤ C * w a) :
    ∃ C' : ℝ≥0, ∀ a (ha : a ∈ F ⊔ k⟮g⟯) (haN : a ∈ N), w (D ⟨a, haN⟩) ≤ C' * w a := by
  have hint : IsIntegral F g := hg.isIntegral
  obtain ⟨K, hK⟩ := norm_le_of_lagrange_interpolate F hF g hg
  set d := (minpoly F g).natDegree
  set B : ℕ → ℝ≥0 := fun j => C * w g ^ j + w g ^ (j - 1) * w (D ⟨g, hgN⟩)
  refine ⟨K * ∑ j ∈ Finset.range d, B j, fun a ha haN => ?_⟩
  obtain ⟨P, hP, rfl⟩ := mem_sup_adjoin_simple hint ha
  have hsum : (⟨aeval g P, haN⟩ : N) =
      ∑ j ∈ Finset.range d, (⟨(P.coeff j : Ω), hFN (P.coeff j).2⟩ : N) * (⟨g, hgN⟩ : N) ^ j := by
    apply Subtype.ext
    show aeval g P = _
    rw [aeval_eq_sum_range' hP]
    simp only [AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_pow, MulMemClass.coe_mul,
      Algebra.smul_def, IntermediateField.algebraMap_apply]
    rfl
  rw [hsum, map_sum]
  apply Valuation.map_sum_le
  intro j hj
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  have hc := hK P hP j
  have hDc := hC _ (P.coeff j).2
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at *
  refine (valuation_add_le _ _).trans ?_
  simp only [SubmonoidClass.coe_pow, map_mul, map_pow]
  have hn : w (algebraMap ℕ Ω j) ≤ 1 := by
    have := valuation_natCast_le_one (w := w) j; rwa [← map_natCast (algebraMap ℕ Ω) j] at this
  have hB : B j ≤ ∑ j ∈ Finset.range d, B j :=
    Finset.single_le_sum (f := B) (fun _ _ => zero_le) hj
  calc w (P.coeff j : Ω) * (w (algebraMap ℕ Ω j) * (w g ^ (j - 1) * w (D ⟨g, hgN⟩))) +
        w g ^ j * w (D ⟨(P.coeff j : Ω), hFN (P.coeff j).2⟩)
      ≤ (K * w (aeval g P)) * (1 * (w g ^ (j - 1) * w (D ⟨g, hgN⟩))) +
        w g ^ j * (C * (K * w (aeval g P))) := by
          gcongr; exact hDc.trans (by gcongr)
    _ = K * w (aeval g P) * B j := by simp only [B]; ring
    _ ≤ K * w (aeval g P) * ∑ j ∈ Finset.range d, B j := by gcongr
    _ = (K * ∑ j ∈ Finset.range d, B j) * w (aeval g P) := by ring

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds
