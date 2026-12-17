import Desingularization.SemistableReduction.SncBlowups.SeriesCoefficientSubalgebra
import Desingularization.SemistableReduction.SncBlowups.GaussExtensionLiftDefs
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableChartAtMultiGaussExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def toMonoidWithZeroHom (w : Desingularization.LogRegularModels.SeminormPoint k K) (h : w.R = ⊤) : K →*₀ ℝ where
  toFun := w.v
  map_zero' := (w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl)
  map_one' := w.one
  map_mul' := fun x y => w.mul x (by rw [h]; trivial) y (by rw [h]; trivial)

theorem toMonoidWithZeroHom_apply (w : Desingularization.LogRegularModels.SeminormPoint k K) (h : w.R = ⊤) (x : K) : toMonoidWithZeroHom w h x = w.v x := rfl

theorem inv_mem_monomialLocalization_of_isMonomial (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (B : Subalgebra k K) {g : K}
    (hg : g ∈ monomialLocalization hR C B) (hm : C.IsMonomial g) : g⁻¹ ∈ monomialLocalization hR C B := by
  obtain ⟨β, hβ, mβ, e⟩ := hg
  refine ⟨g * β, e, isMonomial_mul hR C hm mβ, ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ (ne_zero_of_isMonomial C hm), one_mul]
  exact hβ

theorem isDeformation_of_isPureTranscendentalExtension {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hv : IsPureTranscendentalExtension i v) (τ : SeriesAlgHom k K' σ)
    (h1 : ∀ f, constantCoeff (τ (i f)) = i f) (h2 : ∀ a, constantCoeff (τ (v a)) = v a) : IsDeformation τ := by
  let φ : K' →+* K' := (constantCoeff (σ := σ) (R := K')).comp τ.toRingHom
  have hle : (IntermediateField.adjoin k (Set.range i ∪ Set.range v)).toSubfield ≤
      φ.eqLocusField (RingHom.id K') := by
    refine IntermediateField.adjoin_le_subfield (F := k) (S := Set.range i ∪ Set.range v) ?_ ?_
    · rintro _ ⟨c, rfl⟩
      show φ _ = _
      rw [← i.commutes c]
      exact h1 _
    · rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
      · exact h1 f
      · exact h2 a
  intro f
  have hf : f ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by
    rw [hv.2]
    trivial
  exact hle hf

theorem exists_pow_eq_mul_of_mem_monomials {z : Subalgebra k K} {p m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) z) :
    ∃ (n : ℕ) (c : K), c ∈ z ∧ p ^ n = c * m := by
  obtain ⟨-, -, hsub⟩ := hm
  have hp : p ∈ Cubes.principalIdeal p z := Submodule.subset_span (Set.mem_singleton p)
  obtain ⟨_, n, hn⟩ := hsub hp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show p ^ n ∈ Submodule.span z {m} from hn)
  exact ⟨n, c, c.2, by rw [← hc, Subalgebra.smul_def, smul_eq_mul]⟩

theorem isEssentiallyFiniteType_of_isPoint {R : Subalgebra k K} (h : IsPoint R) : IsEssentiallyFiniteType R := by
  obtain ⟨A, hA, hm⟩ := h
  exact ⟨A, hA.1, hA.2.1, hm⟩

section
variable (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η)
include hR

theorem monomialCoord_mem (l : Fin C.r) : C.x l ∈ C.R := ((hR.mon C).1 l).1

theorem one_div_monomialCoord_not_mem (l : Fin C.r) : 1 / C.x l ∉ C.R := by
  intro h
  apply ((hR.mon C).1 l).2
  refine ⟨monomialCoord_mem hR C l, C.x_ne l, ?_⟩
  rwa [one_div] at h

theorem div_monomialCoord_mem_or_of_mul_div_mem (l : Fin C.r) {f g : K} (hf : f ∈ C.R) (hg : g ∈ C.R) (h : f * g / C.x l ∈ C.R) :
    f / C.x l ∈ C.R ∨ g / C.x l ∈ C.R := (hR.mon C).2.2.1 l f hf g hg h

theorem div_monomialCoord_mem_of_pow_div_mem (l : Fin C.r) {f : K} (hf : f ∈ C.R) (n : ℕ) (h : f ^ n / C.x l ∈ C.R) :
    f / C.x l ∈ C.R := by
  induction n with
  | zero =>
    rw [pow_zero] at h
    exact absurd h (one_div_monomialCoord_not_mem hR C l)
  | succ n ih =>
    rw [pow_succ] at h
    rcases div_monomialCoord_mem_or_of_mul_div_mem hR C l (C.R.pow_mem hf n) hf h with h1 | h1
    · exact ih h1
    · exact h1

theorem mem_of_prod_div_monomialCoord_mem (hnd : ∀ l l', l ≠ l' → C.x l' / C.x l ∉ C.R) (l : Fin C.r) (s : Finset (Fin C.r))
    (h : (∏ b ∈ s, C.x b) / C.x l ∈ C.R) : l ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h (one_div_monomialCoord_not_mem hR C l)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases div_monomialCoord_mem_or_of_mul_div_mem hR C l (monomialCoord_mem hR C a)
      (Subalgebra.prod_mem _ fun b _ => monomialCoord_mem hR C b) h with h1 | h1
    · by_cases hla : l = a
      · rw [hla]
        exact Finset.mem_insert_self _ _
      · exact absurd h1 (hnd l a hla)
    · exact Finset.mem_insert_of_mem (ih h1)

theorem div_prod_monomialCoord_mem_of_forall_div_mem (hnd : ∀ l l', l ≠ l' → C.x l' / C.x l ∉ C.R) {f : K} (hf : f ∈ C.R)
    (h : ∀ l, f / C.x l ∈ C.R) (s : Finset (Fin C.r)) : f / ∏ b ∈ s, C.x b ∈ C.R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, div_one]
    exact hf
  | insert a s ha ih =>
    have hP : ∏ b ∈ s, C.x b ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => C.x_ne b
    have e : f = (f / ∏ b ∈ s, C.x b) * ∏ b ∈ s, C.x b := (div_mul_cancel₀ _ hP).symm
    have h2 : (f / ∏ b ∈ s, C.x b) * (∏ b ∈ s, C.x b) / C.x a ∈ C.R := by
      rw [← e]
      exact h a
    rcases div_monomialCoord_mem_or_of_mul_div_mem hR C a ih (Subalgebra.prod_mem _ fun b _ => monomialCoord_mem hR C b) h2 with h3 | h3
    · rw [Finset.prod_insert ha, div_mul_eq_div_div_swap]
      exact h3
    · exact absurd (mem_of_prod_div_monomialCoord_mem hR C hnd a s h3) ha

theorem monomialCoord_div_monomialCoord_not_mem (hS : SncLogCoordProperties k) (l l' : Fin C.r) (hl : l ≠ l') : C.x l' / C.x l ∉ C.R := by
  classical
  intro hg
  obtain ⟨L, hr, -, -, hQ, he, -, -⟩ := hR.toLog C {∏ i, C.x i} rfl
  have hE : IsEssentiallyFiniteType C.R := isEssentiallyFiniteType_of_isPoint C.pt
  set g := C.x l' / C.x l with hgdef
  let a : Fin L.r → K := fun i =>
    (Pi.single l' (1 : K) : Fin C.r → K) (Fin.cast hr i) +
      (Pi.single l (-g : K) : Fin C.r → K) (Fin.cast hr i)
  have hs0 : ∑ i, a i * (L.e i : K) = 0 := by
    simp_rw [he]
    rw [show (∑ i : Fin L.r, a i * C.x (Fin.cast hr i)) =
        ∑ j : Fin C.r, ((Pi.single l' (1 : K) : Fin C.r → K) j +
          (Pi.single l (-g : K) : Fin C.r → K) j) * C.x j from
      Fintype.sum_equiv (finCongr hr) _ _ (fun i => rfl)]
    simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hgdef, neg_mul, div_mul_cancel₀ _ (C.x_ne l), add_neg_cancel]
  have hsum : ∑ i, a i * (L.e i : K) + ∑ j, (0 : K) * L.y j ∈
      ((Submodule.span C.R (Desingularization.LogRegularModels.nonUnits C.R) * Submodule.span C.R (Desingularization.LogRegularModels.nonUnits C.R) : Submodule C.R K) : Set K) := by
    rw [hs0]
    simp
  have ha : ∀ i, a i ∈ C.R := fun i => by
    refine C.R.add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs
    · exact C.R.one_mem
    · exact C.R.zero_mem
    · exact C.R.neg_mem hg
    · exact C.R.zero_mem
  obtain ⟨h1, -⟩ := hS.indep L hE hQ a (fun _ => 0) ha (fun _ => C.R.zero_mem) hsum
  have h2 := h1 (Fin.cast hr.symm l')
  have e2 : a (Fin.cast hr.symm l') = 1 := by
    simp only [a, Fin.cast_cast, Fin.cast_eq_self, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hl.symm, add_zero]
  rw [e2] at h2
  exact h2.2 (isUnitIn_one _)

theorem exists_pow_div_mem_of_isMonomial {p h : K} (hh : h ∈ C.R) (hm : C.IsMonomial h) (hpx : p / ∏ l, C.x l ∈ C.R) :
    ∃ M : ℕ, p ^ M / h ∈ C.R := by
  have hmono := ((hR.mon C).2.1 h hh).1 hm
  obtain ⟨n, c, hc, e⟩ := exists_pow_eq_mul_of_mem_monomials hmono
  have hP : ∏ l, C.x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => C.x_ne b
  have h0 : h ≠ 0 := ne_zero_of_isMonomial C hm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact pow_ne_zero n hP e
  refine ⟨n, ?_⟩
  have e2 : p ^ n / h = c * (p / ∏ l, C.x l) ^ n := by
    rw [div_pow, ← mul_div_assoc, e]
    field_simp
  rw [e2]
  exact C.R.mul_mem hc (C.R.pow_mem hpx n)
end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableChartAtMultiGaussExtension
