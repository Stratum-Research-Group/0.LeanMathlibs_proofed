import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
universe u

section
variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isUnitIn_comap_iff (φ : K →ₐ[k] L) (S : Subalgebra k L) (x : K) : IsUnitIn (S.comap φ) x ↔ IsUnitIn S (φ x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff φ φ.toRingHom.injective]

theorem dominates_comap (φ : K →ₐ[k] L) {R' R'' : Subalgebra k L} (h : Dominates R' R'') :
    Dominates (R'.comap φ) (R''.comap φ) := by
  refine ⟨fun x hx => h.1 hx, fun x hx => ?_⟩
  have h2 := h.2 ⟨hx.1, fun hu => hx.2 ((isUnitIn_comap_iff φ R'' x).2 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff φ R' x).1 hu)⟩

theorem mem_or_inv_mem_comap (φ : K →ₐ[k] L) {O : Subalgebra k L} (hO : ∀ x : L, x ∈ O ∨ x⁻¹ ∈ O) :
    ∀ x : K, x ∈ O.comap φ ∨ x⁻¹ ∈ O.comap φ := fun x => by
  rcases hO (φ x) with h | h
  · exact Or.inl h
  · right
    show φ x⁻¹ ∈ O
    rw [map_inv₀]
    exact h

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem image_spanIn_subset_spanIn_image (φ : K →ₐ[k] L) {R : Subalgebra k K} {R' : Subalgebra k L} (h : ∀ x ∈ R, φ x ∈ R')
    (S : Set K) : φ '' spanIn R S ⊆ spanIn R' (φ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  show φ x ∈ Submodule.span R' (φ '' S)
  refine Submodule.span_induction (p := fun x _ => φ x ∈ Submodule.span R' (φ '' S)) ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro r a _ ha
    have e : φ (r • a) = (⟨φ r, h r r.2⟩ : R') • φ a := by
      show φ ((r : K) * a) = φ r * φ a
      rw [map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k L} {S T : Set L} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  show (Submodule.span R S : Set L) ⊆ Submodule.span R T
  exact Submodule.span_le.2 h

theorem map_mem_of_mem_normalization (φ : K →ₐ[k] L) (B : Subalgebra k K) (R' : Subalgebra k L)
    (hR' : ∀ y : L, IsIntegral R' y → y ∈ R') (hB : ∀ b ∈ B, φ b ∈ R') : ∀ x ∈ normalization B, φ x ∈ R' := by
  have hle : normalization B ≤ R'.comap φ := by
    refine Algebra.adjoin_le ?_
    intro x hx
    obtain ⟨P, hPm, hP⟩ := (hx : IsIntegral B x)
    let g : B →+* R' := (φ.toRingHom.comp (algebraMap B K)).codRestrict R' (fun b => hB b b.2)
    apply hR'
    refine ⟨P.map g, hPm.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap R' L).comp g = φ.toRingHom.comp (algebraMap B K) := by
      ext b
      rfl
    rw [e]
    have h2 := Polynomial.hom_eval₂ P (algebraMap B K) φ.toRingHom x
    rw [hP, map_zero] at h2
    exact h2.symm
  exact fun x hx => hle hx

theorem exists_isPrime_dominates_localizationAt {A C : Subalgebra k K} (hAC : A ≤ C) [IsLocalRing C] :
    ∃ q : Ideal A, q.IsPrime ∧ Dominates C (localizationAt A q) := by
  let incl : A →+* C := (Subalgebra.inclusion hAC).toRingHom
  let q : Ideal A := (IsLocalRing.maximalIdeal C).comap incl
  have hq : q.IsPrime := Ideal.comap_isPrime incl _
  have hmem : ∀ b : A, b ∉ q ↔ IsUnitIn C (b : K) := fun b => by
    rw [isUnitIn_coe_iff (⟨b, hAC b.2⟩ : C)]
    show incl b ∉ IsLocalRing.maximalIdeal C ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    rfl
  have hle : localizationAt A q ≤ C := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAC hx
    · exact ((hmem b).1 hb).2.2
  refine ⟨q, hq, hle, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hq).1 hx.1
  have hbu := (hmem b).1 hb
  have hau : IsUnitIn C (a : K) := by
    have e : (a : K) = ((a : K) / b) * b := by rw [div_mul_cancel₀ _ hbu.2.1]
    rw [e]
    exact isUnitIn_mul hu hbu
  have ha := isUnitIn_localizationAt_of_not_mem (p := q) ((hmem a).2 hau)
  have hb' := isUnitIn_localizationAt_of_not_mem (p := q) hb
  rw [div_eq_mul_inv]
  refine isUnitIn_mul ha ⟨hb'.2.2, inv_ne_zero hb'.2.1, ?_⟩
  rw [inv_inv]
  exact hb'.1

theorem exists_generator_mem_of_subset_spanIn_singleton {R : Subalgebra k K} [IsLocalRing R] {S : Set K} {j : K} (hj : j ≠ 0)
    (hjS : j ∈ spanIn R S) (hS : S ⊆ spanIn R {j}) : ∃ s ∈ S, s ≠ 0 ∧ spanIn R {s} = spanIn R {j} := by
  let G : Set R := {y | ((y : K) * j) ∈ S}
  have key : ∀ x ∈ Submodule.span R S, ∃ y ∈ Ideal.span G, (y : K) * j = x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∃ y ∈ Ideal.span G, (y : K) * j = x) ?_ ?_ ?_ ?_ hx
    · intro s hs
      obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (hS hs)
      exact ⟨⟨r, hr⟩, Ideal.subset_span (show r * j ∈ S by rw [← e]; exact hs), e.symm⟩
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro a b - - ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      exact ⟨y + z, add_mem hy hz, by push_cast; ring⟩
    · rintro r a - ⟨y, hy, rfl⟩
      exact ⟨r * y, Ideal.mul_mem_left _ _ hy, by show ((r : K) * y) * j = (r : K) * (y * j); ring⟩
  obtain ⟨y, hy, hyj⟩ := key j hjS
  have hy1 : y = 1 := Subtype.ext (by
    have := hyj
    rw [← one_mul j] at this
    exact mul_right_cancel₀ hj (by simpa using this))
  have hnot : ¬ (G ⊆ IsLocalRing.maximalIdeal R) := by
    intro hG
    have := (Ideal.span_le.2 hG) hy
    rw [hy1] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨g, hgG, hgm⟩ := Set.not_subset.1 hnot
  have hgu : IsUnit g := by
    have hgm : g ∉ IsLocalRing.maximalIdeal R := hgm
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hgm
    exact hgm
  have hgU : IsUnitIn R (g : K) := (isUnitIn_coe_iff g).2 hgu
  refine ⟨(g : K) * j, hgG, mul_ne_zero hgU.2.1 hj, ?_⟩
  exact spanIn_singleton_eq_of_mul_eq_of_mul_eq hgU.2.2 g.2 (by rw [← mul_assoc, inv_mul_cancel₀ hgU.2.1, one_mul]) rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase
