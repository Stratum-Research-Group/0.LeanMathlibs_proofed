import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocallySpannedDifferentials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem kaehlerD_union_range_eq_image_of_monomialParameterSet (A : Subalgebra Λ K) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (y : Fin c → K)
    (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hyA : ∀ i, y i ∈ A) (J : Ideal A) :
    ({ω' | ∃ (q : Fin r → ℤ) (hq : q ∈ Q), ω' = D ℤ (A ⧸ J) (Ideal.Quotient.mk J ⟨unitMonomial e q, hQA q hq⟩)} ∪
      Set.range fun j => D ℤ (A ⧸ J) (Ideal.Quotient.mk J ⟨y j, hyA j⟩)) =
      D ℤ (A ⧸ J) '' (Ideal.Quotient.mk J '' monomialParameterSet A Q e y) := by
  ext ω
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, ⟨⟨unitMonomial e q, hQA q hq⟩, Or.inl ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨⟨y j, hyA j⟩, Or.inr ⟨j, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, (⟨q, hq, hx⟩ | ⟨j, hx⟩), rfl⟩, rfl⟩
    · left
      refine ⟨q, hq, ?_⟩
      have hxe : x = ⟨unitMonomial e q, hQA q hq⟩ := Subtype.ext hx
      rw [hxe]
    · right
      refine ⟨j, ?_⟩
      have hxe : x = ⟨y j, hyA j⟩ := Subtype.ext hx
      rw [hxe]

theorem kaehler_mem_span_D_of_le_localization (A B : Subalgebra Λ K) (hAB : A ≤ B) (a : A) {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (y : Fin c → K)
    (hloc : ∀ z : B, ∃ x s : A, IsUnit (Subalgebra.inclusion hAB s) ∧ z * Subalgebra.inclusion hAB s = Subalgebra.inclusion hAB x)
    (hU : ∀ ω : Ω[(A ⧸ Ideal.span {a})⁄ℤ], ω ∈ Submodule.span (A ⧸ Ideal.span {a})
      (D ℤ (A ⧸ Ideal.span {a}) '' (Ideal.Quotient.mk (Ideal.span {a}) '' monomialParameterSet A Q e y))) :
    ∀ ω : Ω[(B ⧸ Ideal.span {Subalgebra.inclusion hAB a})⁄ℤ], ω ∈ Submodule.span (B ⧸ Ideal.span {Subalgebra.inclusion hAB a})
      (D ℤ (B ⧸ Ideal.span {Subalgebra.inclusion hAB a}) ''
        (Ideal.Quotient.mk (Ideal.span {Subalgebra.inclusion hAB a}) '' monomialParameterSet B Q e y)) := by
  let ι : A →+* B := (Subalgebra.inclusion hAB).toRingHom
  have hle : Ideal.span {a} ≤ (Ideal.span {ι a}).comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  let φ : A ⧸ Ideal.span {a} →+* B ⧸ Ideal.span {ι a} := Ideal.quotientMap _ ι hle
  have hφmk : ∀ x : A, φ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ι x) := fun x => rfl
  have h := span_D_map_eq_top_of_span_D_localization φ
    (fun z => by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, s, hs, hws⟩ := hloc w
      refine ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ s, ?_, ?_⟩
      · rw [hφmk]; exact hs.map _
      · rw [hφmk, hφmk, ← map_mul]; exact congrArg _ hws)
    (Ideal.Quotient.mk _ '' monomialParameterSet A Q e y)
    (fun ω => ⟨1, by rw [map_one]; exact isUnit_one, by rw [one_smul]; exact hU ω⟩)
  intro ω
  have hω := h.ge (Submodule.mem_top (x := ω))
  induction hω using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb => exact Submodule.smul_mem _ a hb
  | mem z hz =>
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ := hz
    refine Submodule.subset_span ⟨_, ⟨ι x, ?_, rfl⟩, rfl⟩
    rcases hx with ⟨q, hq, hxq⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨q, hq, hxq⟩
    · exact Or.inr ⟨j, hj⟩

theorem exists_isUnitIn_mul_of_spanIn_eq (R : Subalgebra Λ K) {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hb0 : b ≠ 0)
    (h : spanIn R {a} = spanIn R {b}) : ∃ u, IsUnitIn R u ∧ a = u * b := by
  have h1 : a ∈ spanIn R {b} := h ▸ Submodule.subset_span rfl
  have h2 : b ∈ spanIn R {a} := h.symm ▸ Submodule.subset_span rfl
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h2
  have hx' : a = (x : K) * b := by rw [← hx]; rfl
  have hz' : b = (z : K) * a := by rw [← hz]; rfl
  have hxz : (x : K) * z = 1 := by
    have hb' : b = ((z : K) * x) * b := by rw [mul_assoc, ← hx', ← hz']
    have h3 : ((z : K) * x - 1) * b = 0 := by rw [sub_mul, one_mul, ← hb', sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [mul_comm]; exact sub_eq_zero.1 h4
    · exact absurd h4 hb0
  refine ⟨x, ⟨x.2, fun h0 => by rw [h0, zero_mul] at hxz; exact zero_ne_one hxz, ?_⟩, hx'⟩
  rw [inv_eq_of_mul_eq_one_right hxz]
  exact z.2

theorem spanIn_singleton_mul_of_isUnitIn (R : Subalgebra Λ K) {b u : K} (hu : IsUnitIn R u) :
    spanIn R {b * u} = spanIn R {b} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hbu : b * u = (⟨u, hu.1⟩ : R) • b := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [hbu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hb' : b = (⟨u⁻¹, hu.2.2⟩ : R) • (b * u) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show b = u⁻¹ * (b * u)
      rw [mul_comm b u, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    have hm := Submodule.smul_mem (Submodule.span R {b * u}) (⟨u⁻¹, hu.2.2⟩ : R)
      (Submodule.subset_span (Set.mem_singleton (b * u)))
    rwa [← hb'] at hm

theorem radicalIn_spanIn (R : Subalgebra Λ K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn
  have hs : spanIn R (spanIn R S) = spanIn R S := by
    unfold spanIn
    rw [Submodule.span_eq]
  rw [hs]

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
