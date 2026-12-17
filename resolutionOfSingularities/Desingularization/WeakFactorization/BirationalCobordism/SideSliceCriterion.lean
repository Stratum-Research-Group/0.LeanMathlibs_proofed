import Desingularization.WeakFactorization.BirationalCobordism.HomogeneousUnitsOfWeights
import Desingularization.WeakFactorization.BirationalCobordism.UnitSections
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {F : GradedExtension k K L}
  {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem isGraded_map (F : GradedExtension k K L) (V : Subalgebra k K) : F.grading.IsInvariant (V.map F.embedding) := by
  intro x hx
  obtain ⟨v, -, rfl⟩ := Subalgebra.mem_map.1 ((Subalgebra.mem_toSubmodule _).1 hx)
  have h0 : F.embedding v ∈ F.grading.pc (fun _ => (0 : ℤ)) :=
    (F.mem_grading_iff 0 _).2 ⟨v, by simp⟩
  exact Submodule.mem_iSup_of_mem (fun _ => (0 : ℤ)) (Submodule.mem_inf.2 ⟨h0, hx⟩)

private lemma exists_div_of_mem_localizationAt {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M} {p : Ideal A}
    (hp : p.IsPrime) {x : M} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a b : A, b ∉ p ∧ x = (a : M) / b := by
  have one_nmem : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have ne0 : ∀ b : A, b ∉ p → (b : M) ≠ 0 := fun b hb h => hb (by
    rw [show b = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, one_nmem, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, one_nmem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    have h1 := ne0 b hb
    have h2 := ne0 b' hb'
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨a', b', hb', rfl⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]

private lemma isLocalSubalgebra_of_mem_spec' {M : Type u} [Field M] [Algebra k M] {A R : Subalgebra k M}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨p, hp, rfl⟩ := hR
  have ne0 : ∀ b : A, b ∉ p → (b : M) ≠ 0 := fun b hb h => hb (by
    rw [show b = 0 from Subtype.ext (by simpa using h)]; exact p.zero_mem)
  have memA : ∀ a : A, (a : M) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun a => Algebra.subset_adjoin (Or.inl a.2)
  have memInv : ∀ b : A, b ∉ p → (b : M)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := exists_div_of_mem_localizationAt hp hx
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have e1 : (1 : M) - a / b = ((b - a : A) : M) / b := by
      have := ne0 b hb
      push_cast
      field_simp
    rw [e1]
    refine ⟨?_, div_ne_zero (ne0 _ hba) (ne0 _ hb), ?_⟩
    · rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ (memA _) (memInv _ hb)
    · rw [inv_div, div_eq_mul_inv]; exact Subalgebra.mul_mem _ (memA _) (memInv _ hba)
  · left
    refine ⟨hx, div_ne_zero (ne0 _ ha) (ne0 _ hb), ?_⟩
    rw [inv_div, div_eq_mul_inv]; exact Subalgebra.mul_mem _ (memA _) (memInv _ ha)

private lemma le_of_mem_spec' {M : Type u} [Field M] [Algebra k M] {A R : Subalgebra k M}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem side_properties_of_mem_chartFamily (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D)
    (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) {a d e : ℕ} (hd : 0 < d) (he : e = a * d) {A : Subalgebra k L}
    (hA : A ∈ chartFamily F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e) {R : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) :
    R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) ∧
    (∃ b ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R, b ≤ a) ∧
    (∃ b ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R, a ≤ b) ∧
    ∀ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f → ∀ m s : ℤ, 0 < s * m → f ∈ F.homogeneousPart m →
      ∃ b ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R, 0 < s * ((b : ℤ) - a) := by
  obtain ⟨V, hV, hVY, h, hprod, rfl⟩ := hA
  have hbo : R ∈ basicOpen F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1)
      (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
        (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) V d h := by
    rw [← (hD hH V hV hVY d e hd h hprod).2.2]; exact hR
  obtain ⟨hRB, ⟨R0, hR0V, hlo⟩, hpow⟩ := hbo
  have hR0Y : R0 ∈ Y := hVY hR0V
  have hz : F.gradingElement ≠ 0 := fun hz => F.transcendental (hz ▸ isAlgebraic_zero)
  obtain ⟨a', ha'n, ha'sum, g, hgsec, hg0, rfl⟩ := hprod
  obtain ⟨b, hbn, R1, hR1Y, hlo1, g1, hg1, hg10, hgen1⟩ := hE hH R hRB
  have hγ0 : F.embedding g1 * F.gradingElement ^ b ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hg10) (pow_ne_zero _ hz)
  have hγd : (F.embedding g1 * F.gradingElement ^ b) ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R
      {∏ l, (F.embedding (g l) * F.gradingElement ^ a' l)} := by
    rw [← hpow, homogenizedIdeal_pow_eq_span hgen1 d]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hwt : ∀ l, a' l ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R :=
    fun l => mem_weights_of_factors hR0Y hlo hγ0 hgen1 a' ha'n g (fun l => (hgsec l).2 R0 hR0V) hg0 hγd l
  have hsum : ∑ l, a' l = a * d := by rw [ha'sum, he]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩
  refine ⟨hRB, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have hlt : ∑ _l : Fin d, a < ∑ l, a' l := Finset.sum_lt_sum_of_nonempty hne (fun l _ => hc _ (hwt l))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum, mul_comm] at hlt
    exact lt_irrefl _ hlt
  · by_contra hc
    push Not at hc
    have hlt : ∑ l, a' l < ∑ _l : Fin d, a := Finset.sum_lt_sum_of_nonempty hne (fun l _ => hc _ (hwt l))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum, mul_comm] at hlt
    exact lt_irrefl _ hlt
  · intro f hfA hfu m s hsm hfm
    have hH0 : (∏ l, g l) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun l _ => hg0 l)
    have hh : (∏ l, (F.embedding (g l) * F.gradingElement ^ a' l)) =
        F.embedding (∏ l, g l) * F.gradingElement ^ (a * d) := by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum, hsum]
    rw [hh] at hfA hR hγd
    have hRl := isLocalSubalgebra_of_mem_spec' hR
    have hAR := le_of_mem_spec' hR
    unfold chartAlgebra at hfA hAR
    have hC : F.grading.IsInvariant (Algebra.adjoin k ((V.map F.embedding : Set L) ∪
        (fun f => f / (F.embedding (∏ l, g l) * F.gradingElement ^ (a * d))) ''
          homogeneousSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d)) := by
      apply Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties.inv_adjoin_union F.grading (isGraded_map F V)
      rintro _ ⟨f0, ⟨e0, -, g0, -, rfl⟩, rfl⟩
      refine ⟨fun _ => (e0 : ℤ) - ((a * d : ℕ) : ℤ), (F.mem_grading_iff _ _).2 ⟨g0 / ∏ l, g l, ?_⟩⟩
      rw [map_div₀, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
      ring
    have hCR : Algebra.adjoin k ((V.map F.embedding : Set L) ∪
        (fun f => f / (F.embedding (∏ l, g l) * F.gradingElement ^ (a * d))) ''
          homogeneousSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d) ≤ R :=
      fun x hx => hAR (mem_normalize_iff.2 (by simpa using (isIntegral_algebraMap (R := Algebra.adjoin k ((V.map F.embedding : Set L) ∪
        (fun f => f / (F.embedding (∏ l, g l) * F.gradingElement ^ (a * d))) ''
          homogeneousSections F.embedding F.gradingElement V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d)) (A := L) (x := ⟨x, hx⟩))))
    obtain ⟨x, hxC, hxu, j, hj, hxm⟩ :=
      exists_homogeneous_unit_of_integral F hC hRl hCR (mem_normalize_iff.1 hfA) hfu hfm
    have hs' : 0 < s * ((j : ℤ) * m) := by
      have e1 : s * ((j : ℤ) * m) = (j : ℤ) * (s * m) := by ring
      rw [e1]; exact mul_pos (by exact_mod_cast hj) hsm
    obtain ⟨e', g', hg'sec, -, hu, hse'⟩ :=
      exists_unit_section_of_homogeneous_unit F V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d a (∏ l, g l) hH0
        hRl hCR hxC hxu hxm s hs'
    obtain ⟨-, hu0, huinv⟩ := hu
    have hden0 : F.embedding (∏ l, g l) * F.gradingElement ^ (a * d) ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hH0) (pow_ne_zero _ hz)
    have hnum0 : F.embedding g' * F.gradingElement ^ e' ≠ 0 := fun h0 => hu0 (by rw [h0, zero_div])
    have hgen : (F.embedding g1 * F.gradingElement ^ b) ^ d ∈ _root_.Desingularization.LogRegularModels.spanIn R
        {F.embedding g' * F.gradingElement ^ e'} := by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hγd
      refine Submodule.mem_span_singleton.2 ⟨r * ⟨_, huinv⟩, ?_⟩
      rw [← hr]
      simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
      rw [inv_div]
      have hg'0 : F.embedding g' ≠ 0 := left_ne_zero_of_mul hnum0
      field_simp
    have hs'' : 0 < s * ((e' : ℤ) - d * a) := by
      have e2 : ((e' : ℤ) - d * a) = ((e' : ℤ) - a * d) := by ring
      rw [e2]; exact_mod_cast hse'
    exact exists_weight_of_weightedPower hz hR0Y hlo hRl hγ0 hgen1 (hg'sec.2 R0 hR0V) hnum0 hgen s a hs''

end

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem sideSliceCriterion_of_basicOpenChart (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) :
    SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D := by
  intro hH a ha1 han d e hd he A hA R hR s hs
  obtain ⟨hRB, ⟨a₁, ha₁, ha₁a⟩, ⟨a₂, ha₂, haa₂⟩, hside⟩ := side_properties_of_mem_chartFamily hH hE hD hd he hA hR
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  constructor
  · rintro ⟨-, b₁, hb₁, b₂, hb₂, hb₁q, hq₂⟩
    rcases hs with rfl | rfl
    · have hlt : a < b₂ := by
        by_contra hc
        push Not at hc
        have : (b₂ : ℚ) ≤ a := by exact_mod_cast hc
        push_cast at hq₂
        linarith
      obtain ⟨f, hfA, hfu, hfm⟩ := exists_homogeneous_unit_of_mem_weights hH hD hd he hA hR hb₂
      refine ⟨f, hfA, hfu, ((b₂ : ℤ) - a) * d, ?_, hfm⟩
      have h1 : (0 : ℤ) < (b₂ : ℤ) - a := by omega
      nlinarith [mul_pos h1 hd']
    · have hlt : b₁ < a := by
        by_contra hc
        push Not at hc
        have : (a : ℚ) ≤ b₁ := by exact_mod_cast hc
        push_cast at hb₁q
        linarith
      obtain ⟨f, hfA, hfu, hfm⟩ := exists_homogeneous_unit_of_mem_weights hH hD hd he hA hR hb₁
      refine ⟨f, hfA, hfu, ((b₁ : ℤ) - a) * d, ?_, hfm⟩
      have h1 : (0 : ℤ) < (a : ℤ) - b₁ := by omega
      nlinarith [mul_pos h1 hd']
  · rintro ⟨f, hfA, hfu, m, hsm, hfm⟩
    obtain ⟨b, hb, hsb⟩ := hside f hfA hfu m s hsm hfm
    refine ⟨hRB, ?_⟩
    rcases hs with rfl | rfl
    · have hab : a < b := by omega
      have h1 : (a : ℚ) + 1 ≤ b := by exact_mod_cast hab
      have h2 : (a₁ : ℚ) ≤ a := by exact_mod_cast ha₁a
      refine ⟨a₁, ha₁, b, hb, ?_, ?_⟩ <;> push_cast <;> linarith
    · have hab : b < a := by omega
      have h1 : (b : ℚ) + 1 ≤ a := by exact_mod_cast hab
      have h2 : (a : ℚ) ≤ a₂ := by exact_mod_cast haa₂
      refine ⟨b, hb, a₂, ha₂, ?_, ?_⟩ <;> push_cast <;> linarith

end

end Desingularization.WeakFactorization.BirationalCobordism
