import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinVariablesLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma residueCoord_mem_ring {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (l : Fin C.d) : C.W l ∈ C.R := by
  have hp : IsPrimitive vk (MvPolynomial.X l : MvPolynomial (Fin C.d) k) := by
    classical
    refine ⟨fun m => ?_, ⟨Finsupp.single l 1, by rw [MvPolynomial.coeff_X', if_pos rfl, map_one]⟩⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  have := C.res.1 (MvPolynomial.X l) hp
  simpa using this.1

section
variable {K : Type u} [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hL : IsLocalSubalgebra R)
include hB hL

lemma mem_nonunitsIn_of_mem_span_nonunitsIn : ∀ x ∈ span R (nonunitsIn R), x ∈ nonunitsIn R := fun x hx => by
  rwa [hB.nonU_add hL] at hx

lemma add_mem_nonunitsIn {x y : K} (hx : x ∈ nonunitsIn R) (hy : y ∈ nonunitsIn R) : x + y ∈ nonunitsIn R :=
  mem_nonunitsIn_of_mem_span_nonunitsIn hB hL _ (Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))

lemma mul_mem_nonunitsIn {x y : K} (hx : x ∈ R) (hy : y ∈ nonunitsIn R) : x * y ∈ nonunitsIn R := by
  have : (⟨x, hx⟩ : R) • y ∈ span R (nonunitsIn R) := Submodule.smul_mem _ _ (Submodule.subset_span hy)
  exact mem_nonunitsIn_of_mem_span_nonunitsIn hB hL _ this

lemma neg_mem_nonunitsIn {y : K} (hy : y ∈ nonunitsIn R) : -y ∈ nonunitsIn R := by
  have := mul_mem_nonunitsIn hB hL (R.neg_mem R.one_mem) hy
  simpa using this

lemma sub_mem_nonunitsIn {x y : K} (hx : x ∈ nonunitsIn R) (hy : y ∈ nonunitsIn R) : x - y ∈ nonunitsIn R := by
  rw [sub_eq_add_neg]; exact add_mem_nonunitsIn hB hL hx (neg_mem_nonunitsIn hB hL hy)

lemma zero_mem_nonunitsIn : (0 : K) ∈ nonunitsIn R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

lemma isUnitIn_add_of_mem_nonunitsIn {u n : K} (hu : IsUnitIn R u) (hn : n ∈ nonunitsIn R) : IsUnitIn R (u + n) := by
  have hm : u⁻¹ * n ∈ nonunitsIn R := mul_mem_nonunitsIn hB hL hu.2.2 hn
  have h1 : IsUnitIn R (1 + u⁻¹ * n) := by
    rcases hL (1 + u⁻¹ * n) (R.add_mem R.one_mem hm.1) with h | h
    · exact h
    · exfalso
      have : (1 : K) - (1 + u⁻¹ * n) = -(u⁻¹ * n) := by ring
      rw [this] at h
      exact (neg_mem_nonunitsIn hB hL hm).2 h
  have he : u + n = u * (1 + u⁻¹ * n) := by field_simp [hu.2.1]
  rw [he]
  refine ⟨R.mul_mem hu.1 h1.1, mul_ne_zero hu.2.1 h1.2.1, ?_⟩
  rw [mul_inv]; exact R.mul_mem hu.2.2 h1.2.2

lemma aeval_sub_aeval_mem_nonunitsIn {σ : Type} (q : MvPolynomial σ vk.integer) (g₁ g₂ : σ → K) (h₁ : ∀ j, g₁ j ∈ R) (h₂ : ∀ j, g₂ j ∈ R)
    (hd : ∀ j, g₁ j - g₂ j ∈ nonunitsIn R) :
    MvPolynomial.aeval g₁ q ∈ R ∧ MvPolynomial.aeval g₂ q ∈ R ∧
      MvPolynomial.aeval g₁ q - MvPolynomial.aeval g₂ q ∈ nonunitsIn R := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [R.algebraMap_mem, zero_mem_nonunitsIn hB hL]
  | add p q hp hq =>
    refine ⟨by simpa using R.add_mem hp.1 hq.1, by simpa using R.add_mem hp.2.1 hq.2.1, ?_⟩
    have : MvPolynomial.aeval g₁ (p + q) - MvPolynomial.aeval g₂ (p + q) =
      (MvPolynomial.aeval g₁ p - MvPolynomial.aeval g₂ p) + (MvPolynomial.aeval g₁ q - MvPolynomial.aeval g₂ q) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem_nonunitsIn hB hL hp.2.2 hq.2.2
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨R.mul_mem hp.1 (h₁ j), R.mul_mem hp.2.1 (h₂ j), ?_⟩
    have : MvPolynomial.aeval g₁ p * g₁ j - MvPolynomial.aeval g₂ p * g₂ j =
      g₁ j * (MvPolynomial.aeval g₁ p - MvPolynomial.aeval g₂ p) + MvPolynomial.aeval g₂ p * (g₁ j - g₂ j) := by ring
    rw [this]
    exact add_mem_nonunitsIn hB hL (mul_mem_nonunitsIn hB hL (h₁ j) hp.2.2) (mul_mem_nonunitsIn hB hL hp.2.1 (hd j))

omit hB hL in
lemma exists_map_integer_eq_of_coeff_le_one {σ : Type} {q : MvPolynomial σ k} (hq : ∀ n, vk (q.coeff n) ≤ 1) :
    ∃ q₀ : MvPolynomial σ vk.integer, MvPolynomial.map (algebraMap vk.integer k) q₀ = q := by
  classical
  refine ⟨∑ n ∈ q.support, MvPolynomial.monomial n ⟨q.coeff n, hq n⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPolynomial.map_monomial]
  rfl

omit hB hL in
lemma coeff_pderiv_le_one {σ : Type} {q : MvPolynomial σ k} (hq : ∀ n, vk (q.coeff n) ≤ 1) (j : σ) :
    ∀ n, vk ((MvPolynomial.pderiv j q).coeff n) ≤ 1 := by
  obtain ⟨q₀, rfl⟩ := exists_map_integer_eq_of_coeff_le_one hq
  intro n
  rw [MvPolynomial.pderiv_map, MvPolynomial.coeff_map]
  exact (MvPolynomial.coeff n (MvPolynomial.pderiv j q₀)).2

lemma aeval_sub_aeval_mem_nonunitsIn_of_coeff_le_one {σ : Type} (q : MvPolynomial σ k) (hq : ∀ n, vk (q.coeff n) ≤ 1) (g₁ g₂ : σ → K) (h₁ : ∀ j, g₁ j ∈ R)
    (h₂ : ∀ j, g₂ j ∈ R) (hd : ∀ j, g₁ j - g₂ j ∈ nonunitsIn R) :
    MvPolynomial.aeval g₁ q ∈ R ∧ MvPolynomial.aeval g₂ q ∈ R ∧
      MvPolynomial.aeval g₁ q - MvPolynomial.aeval g₂ q ∈ nonunitsIn R := by
  obtain ⟨q₀, rfl⟩ := exists_map_integer_eq_of_coeff_le_one hq
  simpa only [MvPolynomial.aeval_map_algebraMap] using aeval_sub_aeval_mem_nonunitsIn hB hL q₀ g₁ g₂ h₁ h₂ hd
end

lemma zero_mem_span {K : Type u} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (S : Set K) :
    (0 : K) ∈ span R S := (Submodule.span R S).zero_mem

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}
  (C : FramedSemistableRing η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}
  (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) (hB : SpecLocalizationProperties vk)
include hres hv

lemma mem_and_toFun_lt_one_of_mem_span_variables : ∀ e ∈ span (adjoinVariables C i v) (Set.range v), e ∈ adjoinVariables C i v ∧ η'.v e < 1 := by
  intro e he
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩), (hv a).2⟩
  | zero => exact ⟨(adjoinVariables C i v).zero_mem, by rw [toFun_zero]; norm_num⟩
  | add x y _ _ hx hy =>
    refine ⟨(adjoinVariables C i v).add_mem hx.1 hy.1, ?_⟩
    exact lt_of_le_of_lt (η'.add x (adjoinVariables_mem_and_le_one_of_isRestriction C hres hv x hx.1).1 y (adjoinVariables_mem_and_le_one_of_isRestriction C hres hv y hy.1).1) (max_lt hx.2 hy.2)
  | smul a x _ hx =>
    refine ⟨(adjoinVariables C i v).mul_mem a.2 hx.1, ?_⟩
    show η'.v ((a : K') * x) < 1
    rw [η'.mul _ (adjoinVariables_mem_and_le_one_of_isRestriction C hres hv a a.2).1 x (adjoinVariables_mem_and_le_one_of_isRestriction C hres hv x hx.1).1]
    calc η'.v a * η'.v x ≤ 1 * η'.v x := mul_le_mul_of_nonneg_right (adjoinVariables_mem_and_le_one_of_isRestriction C hres hv a a.2).2 (η'.nonneg _)
      _ < 1 := by simpa using hx.2

omit hres hv in
lemma exists_sub_map_mem_span_variables : ∀ b ∈ adjoinVariables C i v, ∃ c ∈ C.R, b - i c ∈ span (adjoinVariables C i v) (Set.range v) := by
  intro b hb
  have hB' : ∀ x ∈ i '' (C.R : Set K), x ∈ adjoinVariables C i v := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨c, hc, by rw [sub_self]; exact zero_mem_span _ _⟩
    · refine ⟨0, C.R.zero_mem, ?_⟩
      simp only [map_zero, sub_zero]
      exact Submodule.subset_span ⟨a, rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap k K c, C.R.algebraMap_mem c, by
      rw [AlgHom.commutes]; convert zero_mem_span (adjoinVariables C i v) (Set.range v) using 1; exact sub_self _⟩
  | add x y hx' hy' hx hy =>
    obtain ⟨c₁, hc₁, h₁⟩ := hx
    obtain ⟨c₂, hc₂, h₂⟩ := hy
    refine ⟨c₁ + c₂, C.R.add_mem hc₁ hc₂, ?_⟩
    have : x + y - i (c₁ + c₂) = (x - i c₁) + (y - i c₂) := by rw [map_add]; ring
    rw [this]; exact Submodule.add_mem _ h₁ h₂
  | mul x y hx' hy' hx hy =>
    obtain ⟨c₁, hc₁, h₁⟩ := hx
    obtain ⟨c₂, hc₂, h₂⟩ := hy
    refine ⟨c₁ * c₂, C.R.mul_mem hc₁ hc₂, ?_⟩
    have : x * y - i (c₁ * c₂) = y * (x - i c₁) + i c₁ * (y - i c₂) := by rw [map_mul]; ring
    rw [this]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ (⟨y, hy'⟩ : adjoinVariables C i v) h₁
    · exact Submodule.smul_mem _ (⟨i c₁, hB' _ ⟨c₁, hc₁, rfl⟩⟩ : adjoinVariables C i v) h₂

include hB

lemma adjoinVariablesLocalization_isLocalSubalgebra : IsLocalSubalgebra (adjoinVariablesLocalization C hres hv) := (hB.spec_iff.1 (adjoinVariablesLocalization_mem_spec C hres hv)).1

omit hB in
lemma map_mem_adjoinVariablesLocalization {c : K} (hc : c ∈ C.R) : i c ∈ adjoinVariablesLocalization C hres hv :=
  adjoinVariables_le_adjoinVariablesLocalization C hres hv (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩))

lemma map_mem_nonunitsIn_adjoinVariablesLocalization {c : K} (hc : c ∈ nonunitsIn C.R) : i c ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := by
  rw [mem_nonunitsIn_adjoinVariablesLocalization_iff C hres hv hB]
  refine ⟨map_mem_adjoinVariablesLocalization C hres hv hc.1, ?_⟩
  rw [← hres.2]; exact ((C.cen.2 c hc.1).2).2 hc.2

omit hB in
lemma isUnitIn_map_adjoinVariablesLocalization {c : K} (hc : IsUnitIn C.R c) : IsUnitIn (adjoinVariablesLocalization C hres hv) (i c) := by
  refine ⟨map_mem_adjoinVariablesLocalization C hres hv hc.1, by simpa using hc.2.1, ?_⟩
  rw [← map_inv₀]; exact map_mem_adjoinVariablesLocalization C hres hv hc.2.2

lemma mem_nonunitsIn_of_mem_span_variables {e : K'} (he : e ∈ span (adjoinVariables C i v) (Set.range v)) : e ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := by
  rw [mem_nonunitsIn_adjoinVariablesLocalization_iff C hres hv hB]
  exact ⟨adjoinVariables_le_adjoinVariablesLocalization C hres hv (mem_and_toFun_lt_one_of_mem_span_variables C hres hv e he).1, (mem_and_toFun_lt_one_of_mem_span_variables C hres hv e he).2⟩

lemma exists_sub_map_mem_nonunitsIn : ∀ f ∈ adjoinVariablesLocalization C hres hv, ∃ r ∈ C.R, f - i r ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := by
  intro f hf
  have hL := adjoinVariablesLocalization_isLocalSubalgebra C hres hv hB
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (adjoinVariablesLocalization_mem_spec C hres hv)).2).2 _ hf
  obtain ⟨ca, hca, hea⟩ := exists_sub_map_mem_span_variables C a ha
  obtain ⟨cb, hcb, heb⟩ := exists_sub_map_mem_span_variables C b hb
  have hea' := mem_nonunitsIn_of_mem_span_variables C hres hv hB hea
  have heb' := mem_nonunitsIn_of_mem_span_variables C hres hv hB heb
  have hicb : IsUnitIn (adjoinVariablesLocalization C hres hv) (i cb) := by
    rcases hL (i cb) (map_mem_adjoinVariablesLocalization C hres hv hcb) with h | h
    · exact h
    · by_contra hn
      have h1 : i cb ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := ⟨map_mem_adjoinVariablesLocalization C hres hv hcb, hn⟩
      have : b = (b - i cb) + i cb := by ring
      have h2 := (add_mem_nonunitsIn hB hL heb' h1).2
      rw [← this] at h2
      exact h2 hbU
  have hcbU : IsUnitIn C.R cb := by
    have h1 := toFun_eq_one_of_isUnitIn_adjoinVariablesLocalization C hres hv hicb
    rw [← hres.2] at h1
    by_contra hn
    have := ((C.cen.2 cb hcb).2).2 hn
    rw [h1] at this; exact lt_irrefl _ this
  refine ⟨ca * cb⁻¹, C.R.mul_mem hca hcbU.2.2, ?_⟩
  have hbi : b⁻¹ ∈ adjoinVariablesLocalization C hres hv := hbU.2.2
  have hcbi : (i cb)⁻¹ ∈ adjoinVariablesLocalization C hres hv := hicb.2.2
  have heq : a / b - i (ca * cb⁻¹) = b⁻¹ * (a - i ca) + (i ca * (b⁻¹ * (i cb)⁻¹)) * (-(b - i cb)) := by
    rw [map_mul, map_inv₀]
    field_simp [hbU.2.1, hicb.2.1]
    ring
  rw [heq]
  refine add_mem_nonunitsIn hB hL (mul_mem_nonunitsIn hB hL hbi hea') (mul_mem_nonunitsIn hB hL ?_ (neg_mem_nonunitsIn hB hL heb'))
  exact (adjoinVariablesLocalization C hres hv).mul_mem (map_mem_adjoinVariablesLocalization C hres hv hca) ((adjoinVariablesLocalization C hres hv).mul_mem hbi hcbi)

omit hres hv hB in
lemma aeval_comp_algHom {σ : Type} (g : σ → K) (p : MvPolynomial σ k) :
    MvPolynomial.aeval (fun l => i (g l)) p = i (MvPolynomial.aeval g p) := by
  have := MvPolynomial.comp_aeval (R := k) g i
  exact (DFunLike.congr_fun this p).symm

omit hB in
lemma map_mem_span_image {S : Set K} {c : K} (hc : c ∈ span C.R S) : i c ∈ span (adjoinVariablesLocalization C hres hv) (i '' S) := by
  induction hc using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem_span _ _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : i (a • x) = (⟨i a, map_mem_adjoinVariablesLocalization C hres hv a.2⟩ : adjoinVariablesLocalization C hres hv) • i x := by
      show i ((a : K) * x) = i a * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

omit hB in
lemma mem_span_adjoinVariablesLocalization_of_mem_span {S : Set K'} {e : K'} (he : e ∈ span (adjoinVariables C i v) S) : e ∈ span (adjoinVariablesLocalization C hres hv) S := by
  induction he using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem_span _ _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, adjoinVariables_le_adjoinVariablesLocalization C hres hv a.2⟩ : adjoinVariablesLocalization C hres hv) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma nonunitsIn_adjoinVariablesLocalization_eq_span : nonunitsIn (adjoinVariablesLocalization C hres hv) =
    span (adjoinVariablesLocalization C hres hv) ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K' c} ∪ {algebraMap k K' C.ϖ / ∏ b, i (C.x b)} ∪
      Set.range (fun b => i (C.x b)) ∪ Set.range (fun a => i (C.y a)) ∪ Set.range (Fin.append (fun b => i (C.x' b)) v)) := by
  have hL := adjoinVariablesLocalization_isLocalSubalgebra C hres hv hB
  set S := {f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K' c} ∪ {algebraMap k K' C.ϖ / ∏ b, i (C.x b)} ∪
      Set.range (fun b => i (C.x b)) ∪ Set.range (fun a => i (C.y a)) ∪ Set.range (Fin.append (fun b => i (C.x' b)) v) with hS
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (adjoinVariablesLocalization_mem_spec C hres hv)).2).2 _ hf.1
    obtain ⟨ca, hca, hea⟩ := exists_sub_map_mem_span_variables C a ha
    have haN : a ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := by
      have : a = b * (a / b) := by field_simp [hbU.2.1]
      rw [this]; exact mul_mem_nonunitsIn hB hL hbU.1 hf
    have hicaN : i ca ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := by
      have : i ca = a - (a - i ca) := by ring
      rw [this]; exact sub_mem_nonunitsIn hB hL haN (mem_nonunitsIn_of_mem_span_variables C hres hv hB hea)
    have hcaN : ca ∈ nonunitsIn C.R := by
      rw [mem_nonunitsIn_adjoinVariablesLocalization_iff C hres hv hB, ← hres.2] at hicaN
      exact ⟨hca, ((C.cen.2 ca hca).2).1 hicaN.2⟩
    have hS1 : i '' ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪ {algebraMap k K C.ϖ / ∏ b, C.x b} ∪ Set.range C.x ∪
        Set.range C.y ∪ Set.range C.x') ⊆ S := by
      rintro z ⟨c, ((((⟨c', hc', rfl⟩ | hc) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c', hc', i.commutes c'⟩)))
      · rw [Set.mem_singleton_iff.1 hc, map_div₀, map_prod, AlgHom.commutes]
        exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact Or.inl (Or.inr ⟨j, rfl⟩)
      · exact Or.inr ⟨Fin.castAdd s j, by simp⟩
    have hS2 : Set.range v ⊆ S := by
      rintro z ⟨j, rfl⟩
      exact Or.inr ⟨Fin.natAdd C.s j, by simp⟩
    have h1 : i ca ∈ span (adjoinVariablesLocalization C hres hv) S := by
      rw [C.maxl] at hcaN
      exact Submodule.span_mono hS1 (map_mem_span_image C hres hv hcaN)
    have h2 : a - i ca ∈ span (adjoinVariablesLocalization C hres hv) S := Submodule.span_mono hS2 (mem_span_adjoinVariablesLocalization_of_mem_span C hres hv hea)
    have h3 : a ∈ span (adjoinVariablesLocalization C hres hv) S := by
      have : a = i ca + (a - i ca) := by ring
      rw [this]; exact Submodule.add_mem _ h1 h2
    have : a / b = (⟨b⁻¹, hbU.2.2⟩ : adjoinVariablesLocalization C hres hv) • a := by
      show a / b = b⁻¹ * a
      ring
    rw [this]; exact Submodule.smul_mem _ _ h3
  · intro hf
    refine mem_nonunitsIn_of_mem_span_nonunitsIn hB hL f (Submodule.span_mono ?_ hf)
    have hC : ∀ g ∈ ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪ {algebraMap k K C.ϖ / ∏ b, C.x b} ∪ Set.range C.x ∪
        Set.range C.y ∪ Set.range C.x'), i g ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) := fun g hg =>
      map_mem_nonunitsIn_adjoinVariablesLocalization C hres hv hB (by rw [C.maxl]; exact Submodule.subset_span hg)
    rintro z ((((⟨c, hc, rfl⟩ | hz) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [← AlgHom.commutes i c]; exact hC _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩))))
    · rw [Set.mem_singleton_iff.1 hz, ← AlgHom.commutes i C.ϖ, ← map_prod, ← map_div₀]
      exact hC _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    · exact hC _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact hC _ (Or.inl (Or.inr ⟨j, rfl⟩))
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · rw [Fin.append_left]; exact hC _ (Or.inr ⟨b, rfl⟩)
      · rw [Fin.append_right, mem_nonunitsIn_adjoinVariablesLocalization_iff C hres hv hB]
        exact ⟨adjoinVariables_le_adjoinVariablesLocalization C hres hv (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)), (hv a).2⟩

lemma adjoinVariablesLocalization_isResidueTranscendenceBasis : IsResidueTranscendenceBasis (adjoinVariablesLocalization C hres hv) (fun l => i (C.W l)) := by
  have hL := adjoinVariablesLocalization_isLocalSubalgebra C hres hv hB
  constructor
  · intro p hp
    rw [aeval_comp_algHom]
    exact isUnitIn_map_adjoinVariablesLocalization C hres hv (C.res.1 p hp)
  · intro f hf
    obtain ⟨r, hr, hfr⟩ := exists_sub_map_mem_nonunitsIn C hres hv hB f hf
    obtain ⟨q, hq0, hq⟩ := C.res.2 r hr
    refine ⟨q, hq0, ?_⟩
    have hc := aeval_sub_aeval_mem_nonunitsIn_of_coeff_le_one hB hL q hq0.1 (fun o => Option.elim o f fun l => i (C.W l))
      (fun o => i (Option.elim o r C.W))
      (fun o => by cases o <;> simp [hf, map_mem_adjoinVariablesLocalization C hres hv (residueCoord_mem_ring C _)])
      (fun o => by cases o <;> simp [map_mem_adjoinVariablesLocalization C hres hv hr, map_mem_adjoinVariablesLocalization C hres hv (residueCoord_mem_ring C _)])
      (fun o => by cases o <;> simp [hfr, zero_mem_nonunitsIn hB hL])
    rw [aeval_comp_algHom] at hc
    have : MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q =
      (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q -
        i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q)) + i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q) := by ring
    rw [this]
    exact add_mem_nonunitsIn hB hL hc.2.2 (map_mem_nonunitsIn_adjoinVariablesLocalization C hres hv hB hq)

lemma exists_simple_root_residue_polynomial : ∀ f ∈ adjoinVariablesLocalization C hres hv, ∃ q : MvPolynomial (Option (Fin C.d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
    MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q ∈ nonunitsIn (adjoinVariablesLocalization C hres hv) ∧
    IsUnitIn (adjoinVariablesLocalization C hres hv) (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) (MvPolynomial.pderiv none q)) := by
  have hL := adjoinVariablesLocalization_isLocalSubalgebra C hres hv hB
  intro f hf
  obtain ⟨r, hr, hfr⟩ := exists_sub_map_mem_nonunitsIn C hres hv hB f hf
  obtain ⟨q, hqc, hq, hq'⟩ := C.sep r hr
  have h1 : ∀ o, (fun o => Option.elim o f fun l => i (C.W l)) o ∈ adjoinVariablesLocalization C hres hv :=
    fun o => by cases o <;> simp [hf, map_mem_adjoinVariablesLocalization C hres hv (residueCoord_mem_ring C _)]
  have h2 : ∀ o, (fun o => i (Option.elim o r C.W)) o ∈ adjoinVariablesLocalization C hres hv :=
    fun o => by cases o <;> simp [map_mem_adjoinVariablesLocalization C hres hv hr, map_mem_adjoinVariablesLocalization C hres hv (residueCoord_mem_ring C _)]
  have h3 : ∀ o, (fun o => Option.elim o f fun l => i (C.W l)) o - (fun o => i (Option.elim o r C.W)) o ∈
      nonunitsIn (adjoinVariablesLocalization C hres hv) := fun o => by cases o <;> simp [hfr, zero_mem_nonunitsIn hB hL]
  refine ⟨q, hqc, ?_, ?_⟩
  · have hc := aeval_sub_aeval_mem_nonunitsIn_of_coeff_le_one hB hL q hqc _ _ h1 h2 h3
    rw [aeval_comp_algHom] at hc
    have : MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q =
      (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q -
        i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q)) + i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q) := by ring
    rw [this]
    exact add_mem_nonunitsIn hB hL hc.2.2 (map_mem_nonunitsIn_adjoinVariablesLocalization C hres hv hB hq)
  · have hc := aeval_sub_aeval_mem_nonunitsIn_of_coeff_le_one hB hL (MvPolynomial.pderiv none q) (coeff_pderiv_le_one hqc none) _ _ h1 h2 h3
    rw [aeval_comp_algHom] at hc
    have : MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) (MvPolynomial.pderiv none q) =
      i (MvPolynomial.aeval (fun o => Option.elim o r C.W) (MvPolynomial.pderiv none q)) +
      (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) (MvPolynomial.pderiv none q) -
        i (MvPolynomial.aeval (fun o => Option.elim o r C.W) (MvPolynomial.pderiv none q))) := by ring
    rw [this]
    exact isUnitIn_add_of_mem_nonunitsIn hB hL (isUnitIn_map_adjoinVariablesLocalization C hres hv hq') hc.2.2

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
