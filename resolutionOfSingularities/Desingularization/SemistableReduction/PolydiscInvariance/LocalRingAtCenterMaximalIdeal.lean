import Desingularization.SemistableReduction.PolydiscInvariance.LocalRingAtCenter
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

lemma residueCoord_mem_ring {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (l : Fin C.d) : C.W l ∈ C.R := by
  have := C.res.1 (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)
  simpa using this.1

section
variable {K : Type u} [Field K] [Algebra k K] (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R)
include hB hL

lemma mem_nonUnits_of_mem_spanIn_nonUnits : ∀ x ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R), x ∈ Desingularization.LogRegularModels.nonUnits R := fun x hx => by
  rwa [hB.nonU_add hL] at hx

lemma add_mem_nonUnits {x y : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) (hy : y ∈ Desingularization.LogRegularModels.nonUnits R) : x + y ∈ Desingularization.LogRegularModels.nonUnits R :=
  mem_nonUnits_of_mem_spanIn_nonUnits hB hL _ (Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))

lemma mul_mem_nonUnits {x y : K} (hx : x ∈ R) (hy : y ∈ Desingularization.LogRegularModels.nonUnits R) : x * y ∈ Desingularization.LogRegularModels.nonUnits R := by
  have : (⟨x, hx⟩ : R) • y ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) := Submodule.smul_mem _ _ (Submodule.subset_span hy)
  exact mem_nonUnits_of_mem_spanIn_nonUnits hB hL _ this

lemma neg_mem_nonUnits {y : K} (hy : y ∈ Desingularization.LogRegularModels.nonUnits R) : -y ∈ Desingularization.LogRegularModels.nonUnits R := by
  have := mul_mem_nonUnits hB hL (R.neg_mem R.one_mem) hy
  simpa using this

lemma sub_mem_nonUnits {x y : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits R) (hy : y ∈ Desingularization.LogRegularModels.nonUnits R) : x - y ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [sub_eq_add_neg]; exact add_mem_nonUnits hB hL hx (neg_mem_nonUnits hB hL hy)

lemma zero_mem_nonUnits : (0 : K) ∈ Desingularization.LogRegularModels.nonUnits R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

lemma isUnitIn_add_of_mem_nonUnits {u n : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) (hn : n ∈ Desingularization.LogRegularModels.nonUnits R) : Desingularization.LogRegularModels.IsUnitIn R (u + n) := by
  have hm : u⁻¹ * n ∈ Desingularization.LogRegularModels.nonUnits R := mul_mem_nonUnits hB hL hu.2.2 hn
  have h1 : Desingularization.LogRegularModels.IsUnitIn R (1 + u⁻¹ * n) := by
    rcases hL (1 + u⁻¹ * n) (R.add_mem R.one_mem hm.1) with h | h
    · exact h
    · exfalso
      have : (1 : K) - (1 + u⁻¹ * n) = -(u⁻¹ * n) := by ring
      rw [this] at h
      exact (neg_mem_nonUnits hB hL hm).2 h
  have he : u + n = u * (1 + u⁻¹ * n) := by field_simp [hu.2.1]
  rw [he]
  refine ⟨R.mul_mem hu.1 h1.1, mul_ne_zero hu.2.1 h1.2.1, ?_⟩
  rw [mul_inv]; exact R.mul_mem hu.2.2 h1.2.2

lemma aeval_sub_aeval_mem_nonUnits {σ : Type} (q : MvPolynomial σ k) (g₁ g₂ : σ → K) (h₁ : ∀ j, g₁ j ∈ R) (h₂ : ∀ j, g₂ j ∈ R)
    (hd : ∀ j, g₁ j - g₂ j ∈ Desingularization.LogRegularModels.nonUnits R) :
    MvPolynomial.aeval g₁ q ∈ R ∧ MvPolynomial.aeval g₂ q ∈ R ∧
      MvPolynomial.aeval g₁ q - MvPolynomial.aeval g₂ q ∈ Desingularization.LogRegularModels.nonUnits R := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [R.algebraMap_mem, zero_mem_nonUnits hB hL]
  | add p q hp hq =>
    refine ⟨by simpa using R.add_mem hp.1 hq.1, by simpa using R.add_mem hp.2.1 hq.2.1, ?_⟩
    have : MvPolynomial.aeval g₁ (p + q) - MvPolynomial.aeval g₂ (p + q) =
      (MvPolynomial.aeval g₁ p - MvPolynomial.aeval g₂ p) + (MvPolynomial.aeval g₁ q - MvPolynomial.aeval g₂ q) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem_nonUnits hB hL hp.2.2 hq.2.2
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨R.mul_mem hp.1 (h₁ j), R.mul_mem hp.2.1 (h₂ j), ?_⟩
    have : MvPolynomial.aeval g₁ p * g₁ j - MvPolynomial.aeval g₂ p * g₂ j =
      g₁ j * (MvPolynomial.aeval g₁ p - MvPolynomial.aeval g₂ p) + MvPolynomial.aeval g₂ p * (g₁ j - g₂ j) := by ring
    rw [this]
    exact add_mem_nonUnits hB hL (mul_mem_nonUnits hB hL (h₁ j) hp.2.2) (mul_mem_nonUnits hB hL hp.2.1 (hd j))
end

lemma zero_mem_spanIn {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S := (Submodule.span R S).zero_mem

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}
  (C : LogCoordinateSystem η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}
  (hres : IsRestriction i η' η) (hv : ∀ a, Desingularization.LogRegularModels.IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) (hB : SubalgebraSpectrumProperties k)
include hres hv

lemma mem_adjoinVars_and_lt_one_of_mem_spanIn : ∀ e ∈ Desingularization.LogRegularModels.spanIn (adjoinVars C i v) (Set.range v), e ∈ adjoinVars C i v ∧ η'.v e < 1 := by
  intro e he
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩), (hv a).2⟩
  | zero => exact ⟨(adjoinVars C i v).zero_mem, by rw [seminormPoint_zero]; norm_num⟩
  | add x y _ _ hx hy =>
    refine ⟨(adjoinVars C i v).add_mem hx.1 hy.1, ?_⟩
    exact lt_of_le_of_lt (η'.add x (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv x hx.1).1 y (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv y hy.1).1) (max_lt hx.2 hy.2)
  | smul a x _ hx =>
    refine ⟨(adjoinVars C i v).mul_mem a.2 hx.1, ?_⟩
    show η'.v ((a : K') * x) < 1
    rw [η'.mul _ (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).1 x (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv x hx.1).1]
    calc η'.v a * η'.v x ≤ 1 * η'.v x := mul_le_mul_of_nonneg_right (mem_ring_and_toFun_le_one_of_mem_adjoinVars C hres hv a a.2).2 (η'.nonneg _)
      _ < 1 := by simpa using hx.2

omit hres hv in
lemma exists_sub_mem_spanIn_adjoinVars : ∀ b ∈ adjoinVars C i v, ∃ c ∈ C.R, b - i c ∈ Desingularization.LogRegularModels.spanIn (adjoinVars C i v) (Set.range v) := by
  intro b hb
  have hB' : ∀ x ∈ i '' (C.R : Set K), x ∈ adjoinVars C i v := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨c, hc, by rw [sub_self]; exact zero_mem_spanIn _ _⟩
    · refine ⟨0, C.R.zero_mem, ?_⟩
      simp only [map_zero, sub_zero]
      exact Submodule.subset_span ⟨a, rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap k K c, C.R.algebraMap_mem c, by rw [AlgHom.commutes, sub_self]; exact zero_mem_spanIn _ _⟩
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
    · exact Submodule.smul_mem _ (⟨y, hy'⟩ : adjoinVars C i v) h₁
    · exact Submodule.smul_mem _ (⟨i c₁, hB' _ ⟨c₁, hc₁, rfl⟩⟩ : adjoinVars C i v) h₂

include hB

lemma isLocalSubalgebra_localRingAtCenter : IsLocalSubalgebra (localRingAtCenter C hres hv) := (hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).1

omit hB in
lemma algHom_mem_localRingAtCenter {c : K} (hc : c ∈ C.R) : i c ∈ localRingAtCenter C hres hv :=
  adjoinVars_le_localRingAtCenter C hres hv (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩))

lemma algHom_mem_nonUnits_localRingAtCenter {c : K} (hc : c ∈ Desingularization.LogRegularModels.nonUnits C.R) : i c ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := by
  rw [mem_nonUnits_localRingAtCenter_iff C hres hv hB]
  refine ⟨algHom_mem_localRingAtCenter C hres hv hc.1, ?_⟩
  rw [← hres.2]; exact ((C.cen.2 c hc.1).2).2 hc.2

omit hB in
lemma isUnitIn_localRingAtCenter_algHom {c : K} (hc : Desingularization.LogRegularModels.IsUnitIn C.R c) : Desingularization.LogRegularModels.IsUnitIn (localRingAtCenter C hres hv) (i c) := by
  refine ⟨algHom_mem_localRingAtCenter C hres hv hc.1, by simpa using hc.2.1, ?_⟩
  rw [← map_inv₀]; exact algHom_mem_localRingAtCenter C hres hv hc.2.2

lemma mem_nonUnits_of_mem_spanIn_vars {e : K'} (he : e ∈ Desingularization.LogRegularModels.spanIn (adjoinVars C i v) (Set.range v)) : e ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := by
  rw [mem_nonUnits_localRingAtCenter_iff C hres hv hB]
  exact ⟨adjoinVars_le_localRingAtCenter C hres hv (mem_adjoinVars_and_lt_one_of_mem_spanIn C hres hv e he).1, (mem_adjoinVars_and_lt_one_of_mem_spanIn C hres hv e he).2⟩

lemma exists_sub_algHom_mem_nonUnits : ∀ f ∈ localRingAtCenter C hres hv, ∃ r ∈ C.R, f - i r ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := by
  intro f hf
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf
  obtain ⟨ca, hca, hea⟩ := exists_sub_mem_spanIn_adjoinVars C a ha
  obtain ⟨cb, hcb, heb⟩ := exists_sub_mem_spanIn_adjoinVars C b hb
  have hea' := mem_nonUnits_of_mem_spanIn_vars C hres hv hB hea
  have heb' := mem_nonUnits_of_mem_spanIn_vars C hres hv hB heb
  have hicb : Desingularization.LogRegularModels.IsUnitIn (localRingAtCenter C hres hv) (i cb) := by
    rcases hL (i cb) (algHom_mem_localRingAtCenter C hres hv hcb) with h | h
    · exact h
    · by_contra hn
      have h1 : i cb ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := ⟨algHom_mem_localRingAtCenter C hres hv hcb, hn⟩
      have : b = (b - i cb) + i cb := by ring
      have h2 := (add_mem_nonUnits hB hL heb' h1).2
      rw [← this] at h2
      exact h2 hbU
  have hcbU : Desingularization.LogRegularModels.IsUnitIn C.R cb := by
    have h1 := toFun_eq_one_of_isUnitIn_localRingAtCenter C hres hv hicb
    rw [← hres.2] at h1
    by_contra hn
    have := ((C.cen.2 cb hcb).2).2 hn
    rw [h1] at this; exact lt_irrefl _ this
  refine ⟨ca * cb⁻¹, C.R.mul_mem hca hcbU.2.2, ?_⟩
  have hbi : b⁻¹ ∈ localRingAtCenter C hres hv := hbU.2.2
  have hcbi : (i cb)⁻¹ ∈ localRingAtCenter C hres hv := hicb.2.2
  have heq : a / b - i (ca * cb⁻¹) = b⁻¹ * (a - i ca) + (i ca * (b⁻¹ * (i cb)⁻¹)) * (-(b - i cb)) := by
    rw [map_mul, map_inv₀]
    field_simp [hbU.2.1, hicb.2.1]
    ring
  rw [heq]
  refine add_mem_nonUnits hB hL (mul_mem_nonUnits hB hL hbi hea') (mul_mem_nonUnits hB hL ?_ (neg_mem_nonUnits hB hL heb'))
  exact (localRingAtCenter C hres hv).mul_mem (algHom_mem_localRingAtCenter C hres hv hca) ((localRingAtCenter C hres hv).mul_mem hbi hcbi)

omit hres hv hB in
lemma aeval_comp_algHom {σ : Type} (g : σ → K) (p : MvPolynomial σ k) :
    MvPolynomial.aeval (fun l => i (g l)) p = i (MvPolynomial.aeval g p) := by
  have := MvPolynomial.comp_aeval (R := k) g i
  exact (DFunLike.congr_fun this p).symm

omit hB in
lemma algHom_mem_spanIn_image {S : Set K} {c : K} (hc : c ∈ Desingularization.LogRegularModels.spanIn C.R S) : i c ∈ Desingularization.LogRegularModels.spanIn (localRingAtCenter C hres hv) (i '' S) := by
  induction hc using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem_spanIn _ _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : i (a • x) = (⟨i a, algHom_mem_localRingAtCenter C hres hv a.2⟩ : localRingAtCenter C hres hv) • i x := by
      show i ((a : K) * x) = i a * i x
      rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

omit hB in
lemma mem_spanIn_localRingAtCenter_of_mem_adjoinVars {S : Set K'} {e : K'} (he : e ∈ Desingularization.LogRegularModels.spanIn (adjoinVars C i v) S) : e ∈ Desingularization.LogRegularModels.spanIn (localRingAtCenter C hres hv) S := by
  induction he using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem_spanIn _ _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, adjoinVars_le_localRingAtCenter C hres hv a.2⟩ : localRingAtCenter C hres hv) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma nonUnits_localRingAtCenter_eq_spanIn : Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) =
    Desingularization.LogRegularModels.spanIn (localRingAtCenter C hres hv) (Set.range (Fin.append (fun b => i (C.x b)) v) ∪ Set.range fun a => i (C.y a)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  set S := Set.range (Fin.append (fun b => i (C.x b)) v) ∪ Set.range fun a => i (C.y a) with hS
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf.1
    obtain ⟨ca, hca, hea⟩ := exists_sub_mem_spanIn_adjoinVars C a ha
    have haN : a ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := by
      have : a = b * (a / b) := by field_simp [hbU.2.1]
      rw [this]; exact mul_mem_nonUnits hB hL hbU.1 hf
    have hicaN : i ca ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := by
      have : i ca = a - (a - i ca) := by ring
      rw [this]; exact sub_mem_nonUnits hB hL haN (mem_nonUnits_of_mem_spanIn_vars C hres hv hB hea)
    have hcaN : ca ∈ Desingularization.LogRegularModels.nonUnits C.R := by
      rw [mem_nonUnits_localRingAtCenter_iff C hres hv hB, ← hres.2] at hicaN
      exact ⟨hca, ((C.cen.2 ca hca).2).1 hicaN.2⟩
    have hS1 : i '' (Set.range C.x ∪ Set.range C.y) ⊆ S := by
      rintro z ⟨c, (⟨j, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl ⟨Fin.castAdd s j, by simp⟩
      · exact Or.inr ⟨j, rfl⟩
    have hS2 : Set.range v ⊆ S := by
      rintro z ⟨j, rfl⟩
      exact Or.inl ⟨Fin.natAdd C.r j, by simp⟩
    have h1 : i ca ∈ Desingularization.LogRegularModels.spanIn (localRingAtCenter C hres hv) S := by
      rw [C.maxl] at hcaN
      exact Submodule.span_mono hS1 (algHom_mem_spanIn_image C hres hv hcaN)
    have h2 : a - i ca ∈ Desingularization.LogRegularModels.spanIn (localRingAtCenter C hres hv) S := Submodule.span_mono hS2 (mem_spanIn_localRingAtCenter_of_mem_adjoinVars C hres hv hea)
    have h3 : a ∈ Desingularization.LogRegularModels.spanIn (localRingAtCenter C hres hv) S := by
      have : a = i ca + (a - i ca) := by ring
      rw [this]; exact Submodule.add_mem _ h1 h2
    have : a / b = (⟨b⁻¹, hbU.2.2⟩ : localRingAtCenter C hres hv) • a := by
      show a / b = b⁻¹ * a
      ring
    rw [this]; exact Submodule.smul_mem _ _ h3
  · intro hf
    refine mem_nonUnits_of_mem_spanIn_nonUnits hB hL f (Submodule.span_mono ?_ hf)
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        refine algHom_mem_nonUnits_localRingAtCenter C hres hv hB ?_
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, rfl⟩)
      · simp only [Fin.append_right]
        rw [mem_nonUnits_localRingAtCenter_iff C hres hv hB]
        exact ⟨adjoinVars_le_localRingAtCenter C hres hv (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)), (hv a).2⟩
    · refine algHom_mem_nonUnits_localRingAtCenter C hres hv hB ?_
      rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

lemma isResidueTranscendenceBasis_localRingAtCenter : Desingularization.LogRegularModels.IsResidueTranscendenceBasis (localRingAtCenter C hres hv) (fun l => i (C.W l)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  constructor
  · intro p hp
    rw [aeval_comp_algHom]
    exact isUnitIn_localRingAtCenter_algHom C hres hv (C.res.1 p hp)
  · intro f hf
    obtain ⟨r, hr, hfr⟩ := exists_sub_algHom_mem_nonUnits C hres hv hB f hf
    obtain ⟨q, hq0, hq⟩ := C.res.2 r hr
    refine ⟨q, hq0, ?_⟩
    have hc := aeval_sub_aeval_mem_nonUnits hB hL q (fun o => Option.elim o f fun l => i (C.W l))
      (fun o => i (Option.elim o r C.W))
      (fun o => by cases o <;> simp [hf, algHom_mem_localRingAtCenter C hres hv (residueCoord_mem_ring C _)])
      (fun o => by cases o <;> simp [algHom_mem_localRingAtCenter C hres hv hr, algHom_mem_localRingAtCenter C hres hv (residueCoord_mem_ring C _)])
      (fun o => by cases o <;> simp [hfr, zero_mem_nonUnits hB hL])
    rw [aeval_comp_algHom] at hc
    have : MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q =
      (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q -
        i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q)) + i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q) := by ring
    rw [this]
    exact add_mem_nonUnits hB hL hc.2.2 (algHom_mem_nonUnits_localRingAtCenter C hres hv hB hq)

lemma exists_simple_root_over_residueCoord : ∀ f ∈ localRingAtCenter C hres hv, ∃ q : MvPolynomial (Option (Fin C.d)) k,
    MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q ∈ Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) ∧
    Desingularization.LogRegularModels.IsUnitIn (localRingAtCenter C hres hv) (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) (MvPolynomial.pderiv none q)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  intro f hf
  obtain ⟨r, hr, hfr⟩ := exists_sub_algHom_mem_nonUnits C hres hv hB f hf
  obtain ⟨q, hq, hq'⟩ := C.sep r hr
  have h1 : ∀ o, (fun o => Option.elim o f fun l => i (C.W l)) o ∈ localRingAtCenter C hres hv :=
    fun o => by cases o <;> simp [hf, algHom_mem_localRingAtCenter C hres hv (residueCoord_mem_ring C _)]
  have h2 : ∀ o, (fun o => i (Option.elim o r C.W)) o ∈ localRingAtCenter C hres hv :=
    fun o => by cases o <;> simp [algHom_mem_localRingAtCenter C hres hv hr, algHom_mem_localRingAtCenter C hres hv (residueCoord_mem_ring C _)]
  have h3 : ∀ o, (fun o => Option.elim o f fun l => i (C.W l)) o - (fun o => i (Option.elim o r C.W)) o ∈
      Desingularization.LogRegularModels.nonUnits (localRingAtCenter C hres hv) := fun o => by cases o <;> simp [hfr, zero_mem_nonUnits hB hL]
  refine ⟨q, ?_, ?_⟩
  · have hc := aeval_sub_aeval_mem_nonUnits hB hL q _ _ h1 h2 h3
    rw [aeval_comp_algHom] at hc
    have : MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q =
      (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) q -
        i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q)) + i (MvPolynomial.aeval (fun o => Option.elim o r C.W) q) := by ring
    rw [this]
    exact add_mem_nonUnits hB hL hc.2.2 (algHom_mem_nonUnits_localRingAtCenter C hres hv hB hq)
  · have hc := aeval_sub_aeval_mem_nonUnits hB hL (MvPolynomial.pderiv none q) _ _ h1 h2 h3
    rw [aeval_comp_algHom] at hc
    have : MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) (MvPolynomial.pderiv none q) =
      i (MvPolynomial.aeval (fun o => Option.elim o r C.W) (MvPolynomial.pderiv none q)) +
      (MvPolynomial.aeval (fun o => Option.elim o f fun l => i (C.W l)) (MvPolynomial.pderiv none q) -
        i (MvPolynomial.aeval (fun o => Option.elim o r C.W) (MvPolynomial.pderiv none q))) := by ring
    rw [this]
    exact isUnitIn_add_of_mem_nonUnits hB hL (isUnitIn_localRingAtCenter_algHom C hres hv hq') hc.2.2

end
end Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
