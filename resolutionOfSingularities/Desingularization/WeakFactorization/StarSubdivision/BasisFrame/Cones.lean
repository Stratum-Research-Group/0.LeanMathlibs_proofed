import Desingularization.WeakFactorization.Fans.Defs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.WeakFactorization

variable {d : ℕ}

theorem cast_zero : _root_.Desingularization.WeakFactorization.Fans.toRatVec (0 : Fin d → ℤ) = 0 := by ext i; simp [_root_.Desingularization.WeakFactorization.Fans.toRatVec]

theorem cast_sum {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℤ) :
    _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.WeakFactorization.Fans.toRatVec (f i) := by
  ext j; simp [_root_.Desingularization.WeakFactorization.Fans.toRatVec, Finset.sum_apply]

theorem cast_injective : Function.Injective (_root_.Desingularization.WeakFactorization.Fans.toRatVec : (Fin d → ℤ) → Fin d → ℚ) := by
  intro v w h; ext i; have := congrFun h i; simpa [_root_.Desingularization.WeakFactorization.Fans.toRatVec] using this

theorem cone_eq_setOf_nonneg_combination (s : Finset (Fin d → ℤ)) :
    rationalCone s = {x | ∃ c : (Fin d → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • _root_.Desingularization.WeakFactorization.Fans.toRatVec v} := rfl

theorem zero_mem_cone (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem add_mem_cone {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) :
    x + y ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := hx; obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => (add_smul _ _ _).symm⟩

theorem smul_mem_cone {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone s) {t : ℚ} (ht : 0 ≤ t) :
    t • x ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ => (smul_smul _ _ _)⟩

theorem cast_mem_cone_of_mem {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (h : v ∈ s) : _root_.Desingularization.WeakFactorization.Fans.toRatVec v ∈ rationalCone s := by
  refine ⟨fun u => if u = v then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v]
  · simp; rfl
  · intro b _ hb; simp [hb]
  · intro hv; exact absurd h hv

theorem sum_mem_cone {ι : Type*} {s : Finset (Fin d → ℤ)} (I : Finset ι) (f : ι → Fin d → ℚ)
    (h : ∀ i ∈ I, f i ∈ rationalCone s) : ∑ i ∈ I, f i ∈ rationalCone s :=
  Finset.sum_induction f (· ∈ rationalCone s) (fun _ _ => add_mem_cone) (zero_mem_cone s) h

theorem cone_subset_cone_of_forall_mem {s t : Finset (Fin d → ℤ)} (h : ∀ v ∈ s, _root_.Desingularization.WeakFactorization.Fans.toRatVec v ∈ rationalCone t) : rationalCone s ⊆ rationalCone t := by
  rintro x ⟨c, hc, rfl⟩
  exact sum_mem_cone s _ fun v hv => smul_mem_cone (h v hv) (hc v)

theorem cone_mono {s t : Finset (Fin d → ℤ)} (h : s ⊆ t) : rationalCone s ⊆ rationalCone t :=
  cone_subset_cone_of_forall_mem fun _ hv => cast_mem_cone_of_mem (h hv)

theorem linearIndependent_cast_basis (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) :
    LinearIndependent ℚ (fun i => _root_.Desingularization.WeakFactorization.Fans.toRatVec (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨⟨D, hD⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (Finset.univ.image g)
  have hD0 : (D : ℚ) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hD; exact_mod_cast this
  choose n hn using fun j => hint (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j))
  have hn' : ∀ j, (n j : ℚ) = D * g j := by
    intro j; have := hn j; simp [Algebra.smul_def] at this; exact this
  have hz : ∑ j, n j • b j = 0 := by
    apply cast_injective
    rw [cast_sum, cast_zero]
    have : ∑ j, _root_.Desingularization.WeakFactorization.Fans.toRatVec (n j • b j) = (D : ℚ) • ∑ j, g j • _root_.Desingularization.WeakFactorization.Fans.toRatVec (b j) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      ext k; simp [_root_.Desingularization.WeakFactorization.Fans.toRatVec, hn' j]; ring
    rw [this, hg, smul_zero]
  have := (Fintype.linearIndependent_iff.mp b.linearIndependent) n hz i
  have h2 := hn' i; rw [this] at h2
  rcases mul_eq_zero.mp h2.symm with h3 | h3
  · exact absurd h3 hD0
  · exact h3

structure BasisFrame (σ : Finset (Fin d → ℤ)) where
  generator : Fin d → (Fin d → ℤ)
  rationalBasis : Module.Basis (Fin d) ℚ (Fin d → ℚ)
  rationalBasis_eq : ∀ i, rationalBasis i = _root_.Desingularization.WeakFactorization.Fans.toRatVec (generator i)
  subset_range_generator : (σ : Set (Fin d → ℤ)) ⊆ Set.range generator

theorem nonempty_frame_of_subset_range_basis {σ : Finset (Fin d → ℤ)}
    (h : ∃ b : Module.Basis (Fin d) ℤ (Fin d → ℤ), (σ : Set (Fin d → ℤ)) ⊆ Set.range b) : Nonempty (BasisFrame σ) := by
  obtain ⟨b, hb⟩ := h
  have hcard : Fintype.card (Fin d) = Module.finrank ℚ (Fin d → ℚ) := by simp
  refine ⟨⟨b, basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_cast_basis b) hcard, fun i => ?_, hb⟩⟩
  simp

theorem _root_.Desingularization.WeakFactorization.RegularFan.nonempty_frame_of_mem_cones {m : ℕ} (Δ : RegularFan m) {σ : Finset (Fin m → ℤ)} (h : σ ∈ Δ.cones) : Nonempty (_root_.Desingularization.WeakFactorization.StarSubdivision.BasisFrame σ) :=
  _root_.Desingularization.WeakFactorization.StarSubdivision.nonempty_frame_of_subset_range_basis (Δ.unimodular σ h)

namespace BasisFrame
variable {σ : Finset (Fin d → ℤ)} (F : BasisFrame σ)

theorem generator_injective : Function.Injective F.generator := by
  intro i j h; apply F.rationalBasis.injective; rw [F.rationalBasis_eq, F.rationalBasis_eq, h]

theorem rationalBasis_repr_generator (i : Fin d) : F.rationalBasis.repr (_root_.Desingularization.WeakFactorization.Fans.toRatVec (F.generator i)) = Finsupp.single i 1 := by
  rw [← F.rationalBasis_eq]; exact F.rationalBasis.repr_self i

noncomputable def coordinateLinearMap (v : Fin d → ℤ) : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, if F.generator i = v then (Finsupp.lapply i).comp F.rationalBasis.repr.toLinearMap else 0

noncomputable def coordinate (x : Fin d → ℚ) (v : Fin d → ℤ) : ℚ := F.coordinateLinearMap v x

theorem coordinate_def (x : Fin d → ℚ) (v : Fin d → ℤ) : F.coordinate x v = ∑ i, if F.generator i = v then F.rationalBasis.repr x i else 0 := by
  unfold coordinate coordinateLinearMap; rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem coordinate_generator (x : Fin d → ℚ) (i : Fin d) : F.coordinate x (F.generator i) = F.rationalBasis.repr x i := by
  rw [coordinate_def]; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [F.generator_injective.ne hj]
  · simp

theorem coordinate_of_not_mem_range (x : Fin d → ℚ) {v : Fin d → ℤ} (hv : v ∉ Set.range F.generator) : F.coordinate x v = 0 := by
  rw [coordinate_def]; refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]; intro h; exact hv ⟨i, h⟩

theorem coordinateLinearMap_apply (v : Fin d → ℤ) (x : Fin d → ℚ) : F.coordinateLinearMap v x = F.coordinate x v := rfl

theorem coordinate_cast (v w : Fin d → ℤ) (hv : v ∈ Set.range F.generator) : F.coordinate (_root_.Desingularization.WeakFactorization.Fans.toRatVec v) w = if v = w then 1 else 0 := by
  obtain ⟨i, rfl⟩ := hv
  by_cases hw : w ∈ Set.range F.generator
  · obtain ⟨j, rfl⟩ := hw
    rw [coordinate_generator, rationalBasis_repr_generator, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, F.generator_injective.ne hij]
  · rw [coordinate_of_not_mem_range _ _ hw, if_neg]; rintro rfl; exact hw ⟨i, rfl⟩

theorem eq_sum_coordinate_smul (x : Fin d → ℚ) : x = ∑ i, F.coordinate x (F.generator i) • _root_.Desingularization.WeakFactorization.Fans.toRatVec (F.generator i) := by
  conv_lhs => rw [← F.rationalBasis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinate_generator, F.rationalBasis_eq]

theorem mem_cone_iff (x : Fin d → ℚ) :
    x ∈ rationalCone σ ↔ (∀ v ∈ σ, 0 ≤ F.coordinate x v) ∧ ∀ i, F.generator i ∉ σ → F.coordinate x (F.generator i) = 0 := by
  rw [cone_eq_setOf_nonneg_combination]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have key : ∀ w, F.coordinate (∑ v ∈ σ, c v • _root_.Desingularization.WeakFactorization.Fans.toRatVec v) w = if w ∈ σ then c w else 0 := by
      intro w
      rw [← coordinateLinearMap_apply, map_sum]
      simp only [map_smul, coordinateLinearMap_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun v hv => by rw [F.coordinate_cast v w (F.subset_range_generator hv)]]
      simp [Finset.sum_ite_eq']
    refine ⟨fun v hv => ?_, fun i hi => ?_⟩
    · rw [key, if_pos hv]; exact hc v
    · rw [key, if_neg hi]
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => if v ∈ σ then F.coordinate x v else 0, fun v => by dsimp only; split_ifs with h; exacts [h1 v h, le_rfl], ?_⟩
    conv_lhs => rw [F.eq_sum_coordinate_smul x]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => F.generator i ∈ σ)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ F.generator i ∈ σ)
      (fun i hi => by rw [h2 i (Finset.mem_filter.mp hi).2, zero_smul]), add_zero]
    have hsum : ∀ g : (Fin d → ℤ) → (Fin d → ℚ),
        ∑ v ∈ σ, g v = ∑ i ∈ Finset.univ.filter (fun i => F.generator i ∈ σ), g (F.generator i) := by
      intro g
      have hs : σ = (Finset.univ.filter fun i => F.generator i ∈ σ).image F.generator := by
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv; obtain ⟨i, rfl⟩ := F.subset_range_generator hv; exact ⟨i, hv, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      rw [← Finset.sum_image (f := g) (fun i _ j _ h => F.generator_injective h)]; congr 1
    rw [hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only; rw [if_pos (Finset.mem_filter.mp hi).2]

end BasisFrame

end Desingularization.WeakFactorization.StarSubdivision
