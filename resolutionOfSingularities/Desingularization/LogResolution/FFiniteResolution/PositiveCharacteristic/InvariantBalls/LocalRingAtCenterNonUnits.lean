import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalRingAtCenter
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R)
include hB hL

lemma mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn : ∀ x ∈ spanIn R (nonUnitsIn R), x ∈ nonUnitsIn R := fun x hx => by
  rwa [hB.nonU_add hL] at hx

lemma add_mem_nonUnitsIn {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) : x + y ∈ nonUnitsIn R :=
  mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn hB hL _ (Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy))

lemma mul_mem_nonUnitsIn {x y : K} (hx : x ∈ R) (hy : y ∈ nonUnitsIn R) : x * y ∈ nonUnitsIn R := by
  have : (⟨x, hx⟩ : R) • y ∈ spanIn R (nonUnitsIn R) := Submodule.smul_mem _ _ (Submodule.subset_span hy)
  exact mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn hB hL _ this

lemma neg_mem_nonUnitsIn {y : K} (hy : y ∈ nonUnitsIn R) : -y ∈ nonUnitsIn R := by
  have := mul_mem_nonUnitsIn hB hL (R.neg_mem R.one_mem) hy
  simpa using this

lemma sub_mem_nonUnitsIn {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) : x - y ∈ nonUnitsIn R := by
  rw [sub_eq_add_neg]; exact add_mem_nonUnitsIn hB hL hx (neg_mem_nonUnitsIn hB hL hy)

lemma zero_mem_nonUnitsIn : (0 : K) ∈ nonUnitsIn R := ⟨R.zero_mem, fun h => h.2.1 rfl⟩

end

lemma zero_mem_spanIn {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    (0 : K) ∈ spanIn R S := (Submodule.span R S).zero_mem

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : SeminormPoint k K} {η' : SeminormPoint k K'}
  (C : LogRegularLocalRing η) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'}
  (hres : IsRestriction i η' η) (hv : ∀ a, IsUnitIn η'.R (v a) ∧ η'.v (v a) < 1) (hB : SubalgebraSpecProperties k)
include hres hv

lemma lt_one_of_mem_spanIn_vars : ∀ e ∈ spanIn (adjoinVars C i v) (Set.range v), e ∈ adjoinVars C i v ∧ η'.v e < 1 := by
  intro e he
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩), (hv a).2⟩
  | zero => exact ⟨(adjoinVars C i v).zero_mem, by rw [apply_zero]; norm_num⟩
  | add x y _ _ hx hy =>
    refine ⟨(adjoinVars C i v).add_mem hx.1 hy.1, ?_⟩
    exact lt_of_le_of_lt (η'.add x (le_one_of_mem_adjoinVars C hres hv x hx.1).1 y (le_one_of_mem_adjoinVars C hres hv y hy.1).1) (max_lt hx.2 hy.2)
  | smul a x _ hx =>
    refine ⟨(adjoinVars C i v).mul_mem a.2 hx.1, ?_⟩
    show η'.v ((a : K') * x) < 1
    rw [η'.mul _ (le_one_of_mem_adjoinVars C hres hv a a.2).1 x (le_one_of_mem_adjoinVars C hres hv x hx.1).1]
    calc η'.v a * η'.v x ≤ 1 * η'.v x := mul_le_mul_of_nonneg_right (le_one_of_mem_adjoinVars C hres hv a a.2).2 (η'.nonneg _)
      _ < 1 := by simpa using hx.2

omit hres hv in
lemma exists_sub_algHom_mem_spanIn_vars : ∀ b ∈ adjoinVars C i v, ∃ c ∈ C.R, b - i c ∈ spanIn (adjoinVars C i v) (Set.range v) := by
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

lemma algHom_mem_nonUnitsIn_localRingAtCenter {c : K} (hc : c ∈ nonUnitsIn C.R) : i c ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
  rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB]
  refine ⟨algHom_mem_localRingAtCenter C hres hv hc.1, ?_⟩
  rw [← hres.2]; exact ((C.cen.2 c hc.1).2).2 hc.2

omit hB in
lemma isUnitIn_algHom_localRingAtCenter {c : K} (hc : IsUnitIn C.R c) : IsUnitIn (localRingAtCenter C hres hv) (i c) := by
  refine ⟨algHom_mem_localRingAtCenter C hres hv hc.1, by simpa using hc.2.1, ?_⟩
  rw [← map_inv₀]; exact algHom_mem_localRingAtCenter C hres hv hc.2.2

lemma mem_nonUnitsIn_of_mem_spanIn_vars {e : K'} (he : e ∈ spanIn (adjoinVars C i v) (Set.range v)) : e ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
  rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB]
  exact ⟨adjoinVars_le_localRingAtCenter C hres hv (lt_one_of_mem_spanIn_vars C hres hv e he).1, (lt_one_of_mem_spanIn_vars C hres hv e he).2⟩

lemma exists_sub_algHom_mem_nonUnitsIn : ∀ f ∈ localRingAtCenter C hres hv, ∃ r ∈ C.R, f - i r ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
  intro f hf
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf
  obtain ⟨ca, hca, hea⟩ := exists_sub_algHom_mem_spanIn_vars C a ha
  obtain ⟨cb, hcb, heb⟩ := exists_sub_algHom_mem_spanIn_vars C b hb
  have hea' := mem_nonUnitsIn_of_mem_spanIn_vars C hres hv hB hea
  have heb' := mem_nonUnitsIn_of_mem_spanIn_vars C hres hv hB heb
  have hicb : IsUnitIn (localRingAtCenter C hres hv) (i cb) := by
    rcases hL (i cb) (algHom_mem_localRingAtCenter C hres hv hcb) with h | h
    · exact h
    · by_contra hn
      have h1 : i cb ∈ nonUnitsIn (localRingAtCenter C hres hv) := ⟨algHom_mem_localRingAtCenter C hres hv hcb, hn⟩
      have : b = (b - i cb) + i cb := by ring
      have h2 := (add_mem_nonUnitsIn hB hL heb' h1).2
      rw [← this] at h2
      exact h2 hbU
  have hcbU : IsUnitIn C.R cb := by
    have h1 := apply_eq_one_of_isUnitIn_localRingAtCenter C hres hv hicb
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
  refine add_mem_nonUnitsIn hB hL (mul_mem_nonUnitsIn hB hL hbi hea') (mul_mem_nonUnitsIn hB hL ?_ (neg_mem_nonUnitsIn hB hL heb'))
  exact (localRingAtCenter C hres hv).mul_mem (algHom_mem_localRingAtCenter C hres hv hca) ((localRingAtCenter C hres hv).mul_mem hbi hcbi)

omit hB in
lemma algHom_mem_spanIn_image {S : Set K} {c : K} (hc : c ∈ spanIn C.R S) : i c ∈ spanIn (localRingAtCenter C hres hv) (i '' S) := by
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
lemma mem_spanIn_localRingAtCenter_of_mem_spanIn {S : Set K'} {e : K'} (he : e ∈ spanIn (adjoinVars C i v) S) : e ∈ spanIn (localRingAtCenter C hres hv) S := by
  induction he using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem_spanIn _ _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, adjoinVars_le_localRingAtCenter C hres hv a.2⟩ : localRingAtCenter C hres hv) • x := rfl
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma nonUnitsIn_localRingAtCenter_eq_spanIn : nonUnitsIn (localRingAtCenter C hres hv) =
    spanIn (localRingAtCenter C hres hv) (Set.range (Fin.append (fun b => i (C.x b)) v) ∪ Set.range fun a => i (C.y a)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  set S := Set.range (Fin.append (fun b => i (C.x b)) v) ∪ Set.range fun a => i (C.y a) with hS
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 (localRingAtCenter_mem_spec C hres hv)).2).2 _ hf.1
    obtain ⟨ca, hca, hea⟩ := exists_sub_algHom_mem_spanIn_vars C a ha
    have haN : a ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
      have : a = b * (a / b) := by field_simp [hbU.2.1]
      rw [this]; exact mul_mem_nonUnitsIn hB hL hbU.1 hf
    have hicaN : i ca ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
      have : i ca = a - (a - i ca) := by ring
      rw [this]; exact sub_mem_nonUnitsIn hB hL haN (mem_nonUnitsIn_of_mem_spanIn_vars C hres hv hB hea)
    have hcaN : ca ∈ nonUnitsIn C.R := by
      rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB, ← hres.2] at hicaN
      exact ⟨hca, ((C.cen.2 ca hca).2).1 hicaN.2⟩
    have hS1 : i '' (Set.range C.x ∪ Set.range C.y) ⊆ S := by
      rintro z ⟨c, (⟨j, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl ⟨Fin.castAdd s j, by simp⟩
      · exact Or.inr ⟨j, rfl⟩
    have hS2 : Set.range v ⊆ S := by
      rintro z ⟨j, rfl⟩
      exact Or.inl ⟨Fin.natAdd C.r j, by simp⟩
    have h1 : i ca ∈ spanIn (localRingAtCenter C hres hv) S := by
      rw [C.maxl] at hcaN
      exact Submodule.span_mono hS1 (algHom_mem_spanIn_image C hres hv hcaN)
    have h2 : a - i ca ∈ spanIn (localRingAtCenter C hres hv) S := Submodule.span_mono hS2 (mem_spanIn_localRingAtCenter_of_mem_spanIn C hres hv hea)
    have h3 : a ∈ spanIn (localRingAtCenter C hres hv) S := by
      have : a = i ca + (a - i ca) := by ring
      rw [this]; exact Submodule.add_mem _ h1 h2
    have : a / b = (⟨b⁻¹, hbU.2.2⟩ : localRingAtCenter C hres hv) • a := by
      show a / b = b⁻¹ * a
      ring
    rw [this]; exact Submodule.smul_mem _ _ h3
  · intro hf
    refine mem_nonUnitsIn_of_mem_spanIn_nonUnitsIn hB hL f (Submodule.span_mono ?_ hf)
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine Fin.addCases (fun b => ?_) (fun a => ?_) j
      · simp only [Fin.append_left]
        refine algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB ?_
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, rfl⟩)
      · simp only [Fin.append_right]
        rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB]
        exact ⟨adjoinVars_le_localRingAtCenter C hres hv (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)), (hv a).2⟩
    · refine algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB ?_
      rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

lemma isResiduePBasisLift_localRingAtCenter : IsResiduePBasisLift (localRingAtCenter C hres hv) (fun l => i (C.W l)) := by
  have hL := isLocalSubalgebra_localRingAtCenter C hres hv hB
  have he : ringExpChar K' = ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K', Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]
  have hp' : 1 < ringExpChar K' := he ▸ C.dim.1
  obtain ⟨hpp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K' hp'
  have : Fact (ringExpChar K').Prime := ⟨hpp⟩
  have hrefl : ∀ c ∈ C.R, i c ∈ nonUnitsIn (localRingAtCenter C hres hv) → c ∈ nonUnitsIn C.R := fun c hc h => by
    rw [mem_nonUnitsIn_localRingAtCenter_iff C hres hv hB, ← hres.2] at h; exact ⟨hc, ((C.cen.2 c hc).2).1 h.2⟩
  have hres0 := C.res
  unfold IsResiduePBasisLift at hres0 ⊢
  rw [← he] at hres0
  obtain ⟨hW, h2, h3⟩ := hres0
  have hsum : ∀ c : (Fin C.d → Fin (ringExpChar K')) → K,
      i (∑ β, (∏ l, C.W l ^ (β l : ℕ)) * c β ^ ringExpChar K') =
        ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * i (c β) ^ ringExpChar K' := fun c => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  have hprod : ∀ β : Fin C.d → Fin (ringExpChar K'), (∏ l, i (C.W l) ^ (β l : ℕ)) ∈ localRingAtCenter C hres hv :=
    fun β => Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (algHom_mem_localRingAtCenter C hres hv (hW l)) _
  refine ⟨fun l => algHom_mem_localRingAtCenter C hres hv (hW l), fun f hf => ?_, fun c hc hs β => ?_⟩
  · obtain ⟨r, hr, hfr⟩ := exists_sub_algHom_mem_nonUnitsIn C hres hv hB f hf
    obtain ⟨c, hcR, hc⟩ := h2 r hr
    refine ⟨fun β => i (c β), fun β => algHom_mem_localRingAtCenter C hres hv (hcR β), ?_⟩
    have e : f - ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * i (c β) ^ ringExpChar K' =
        (f - i r) + i (r - ∑ β, (∏ l, C.W l ^ (β l : ℕ)) * c β ^ ringExpChar K') := by
      rw [map_sub, hsum]; ring
    rw [e]; exact add_mem_nonUnitsIn hB hL hfr (algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB hc)
  · choose r hr hcr using fun β => exists_sub_algHom_mem_nonUnitsIn C hres hv hB (c β) (hc β)
    obtain ⟨q, hq⟩ : ∃ q, ringExpChar K' = q + 1 := ⟨ringExpChar K' - 1, by omega⟩
    have hdiff : ∀ β, c β ^ ringExpChar K' - i (r β) ^ ringExpChar K' ∈ nonUnitsIn (localRingAtCenter C hres hv) := fun β => by
      rw [← sub_pow_char, hq, pow_succ]
      exact mul_mem_nonUnitsIn hB hL (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (hc β) (algHom_mem_localRingAtCenter C hres hv (hr β))) _) (hcr β)
    have hRsum : (∑ β, (∏ l, C.W l ^ (β l : ℕ)) * r β ^ ringExpChar K') ∈ C.R :=
      Subalgebra.sum_mem _ fun β _ => Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (hW l) _) (Subalgebra.pow_mem _ (hr β) _)
    have hs' : i (∑ β, (∏ l, C.W l ^ (β l : ℕ)) * r β ^ ringExpChar K') ∈ nonUnitsIn (localRingAtCenter C hres hv) := by
      rw [hsum]
      have e : ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * i (r β) ^ ringExpChar K' =
          ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * c β ^ ringExpChar K' -
            ∑ β, (∏ l, i (C.W l) ^ (β l : ℕ)) * (c β ^ ringExpChar K' - i (r β) ^ ringExpChar K') := by
        rw [← Finset.sum_sub_distrib]; congr 1; funext β; ring
      rw [e]
      refine sub_mem_nonUnitsIn hB hL hs ?_
      exact Finset.sum_induction _ (· ∈ nonUnitsIn (localRingAtCenter C hres hv)) (fun x y hx hy => add_mem_nonUnitsIn hB hL hx hy)
        (zero_mem_nonUnitsIn hB hL) (fun β _ => mul_mem_nonUnitsIn hB hL (hprod β) (hdiff β))
    have hrN := h3 r hr (hrefl _ hRsum hs') β
    have e : c β = (c β - i (r β)) + i (r β) := by ring
    rw [e]; exact add_mem_nonUnitsIn hB hL (hcr β) (algHom_mem_nonUnitsIn_localRingAtCenter C hres hv hB hrN)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalRingAtCenter
