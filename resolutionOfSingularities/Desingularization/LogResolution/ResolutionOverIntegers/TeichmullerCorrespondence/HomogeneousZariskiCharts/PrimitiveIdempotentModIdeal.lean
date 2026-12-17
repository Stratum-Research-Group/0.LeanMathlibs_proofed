import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentsModP
import Mathlib.RingTheory.Noetherian.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u
namespace IdempotentsUnderCoaction

theorem mem_sup_span_singleton_iff {S : Type*} [CommRing S] {I : Ideal S} {a x : S} :
    x ∈ I ⊔ Ideal.span {a} ↔ ∃ i ∈ I, ∃ t : S, x = i + t * a := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨i, hi, y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨i, hi, t, rfl⟩
  · rintro ⟨i, hi, t, rfl⟩
    exact ⟨i, hi, t * a, Ideal.mem_span_singleton'.2 ⟨t, rfl⟩, rfl⟩

theorem pow_succ_sub_self_mem_of_sq_sub_mem {S : Type*} [CommRing S] {I : Ideal S} {x : S} (hx : x ^ 2 - x ∈ I) (m : ℕ) :
    x ^ (m + 1) - x ∈ I := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : x ^ (m + 1 + 1) - x = x * (x ^ (m + 1) - x) + (x ^ 2 - x) := by ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) hx

theorem mem_of_sq_sub_mem_of_pow_mem {S : Type*} [CommRing S] {I J : Ideal S} (hLe : I ≤ J) {x : S} (hx : x ^ 2 - x ∈ I)
    {m : ℕ} (hm : x ^ m ∈ J) : x ∈ J := by
  cases m with
  | zero =>
    rw [pow_zero] at hm
    rw [(Ideal.eq_top_iff_one J).2 hm]
    trivial
  | succ m =>
    have h1 := hLe (pow_succ_sub_self_mem_of_sq_sub_mem hx m)
    have h2 : x = x ^ (m + 1) - (x ^ (m + 1) - x) := by ring
    rw [h2]
    exact J.sub_mem hm h1

theorem existsPrimitiveIdempotentModIdeal : ExistsPrimitiveIdempotentModIdeal.{u} := by
  intro S _ _ I J hLe hconn
  let 𝒮 : Set (Ideal S) := {K | ∃ ε : S, ε ^ 2 - ε ∈ I ∧ 1 - ε ∈ J ∧ K = I ⊔ Ideal.span {1 - ε}}
  have hne : 𝒮.Nonempty := ⟨I ⊔ Ideal.span {1 - 1}, 1, by simp, by simp, rfl⟩
  obtain ⟨K, ⟨ε, hε2, hε1, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian S S) 𝒮 hne
  refine ⟨ε, hε2, hε1, ?_⟩
  intro e he
  set I' := I ⊔ Ideal.span {1 - ε} with hI'
  have h1ε : 1 - ε ∈ I' := Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨i, hi, t, hit⟩ := mem_sup_span_singleton_iff.1 he
  have he' : (e * ε) ^ 2 - e * ε ∈ I := by
    have h : (e * ε) ^ 2 - e * ε = ε ^ 2 * i + (-(t * ε) + e) * (ε ^ 2 - ε) := by
      have : e ^ 2 - e - i = t * (1 - ε) := by rw [hit]; ring
      linear_combination ε ^ 2 * this
    rw [h]
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hε2)
  have key : ∀ ε₁ : S, ε₁ ^ 2 - ε₁ ∈ I → 1 - ε₁ ∈ J → (1 - ε) * ε₁ ∈ I → 1 - ε₁ ∈ I' := by
    intro ε₁ h2 h1 hprod
    have hle : I' ≤ I ⊔ Ideal.span {1 - ε₁} := by
      refine sup_le le_sup_left ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have : 1 - ε = (1 - ε) * ε₁ + (1 - ε) * (1 - ε₁) := by ring
      rw [SetLike.mem_coe, this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hprod)
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    have heq : I' = I ⊔ Ideal.span {1 - ε₁} :=
      eq_of_le_of_not_lt hle (hmax _ ⟨ε₁, h2, h1, rfl⟩)
    rw [heq]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  rcases hconn (e * ε) (hLe he') with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hin : e * ε ∈ J := mem_of_sq_sub_mem_of_pow_mem hLe he' hm
    have h2 : (ε - e * ε) ^ 2 - (ε - e * ε) ∈ I := by
      have h : (ε - e * ε) ^ 2 - (ε - e * ε) =
          (ε ^ 2 - ε) + ((e * ε) ^ 2 - e * ε) - 2 * e * (ε ^ 2 - ε) := by ring
      rw [h]
      exact I.sub_mem (I.add_mem hε2 he') (I.mul_mem_left _ hε2)
    have h1 : 1 - (ε - e * ε) ∈ J := by
      have : 1 - (ε - e * ε) = (1 - ε) + e * ε := by ring
      rw [this]
      exact J.add_mem hε1 hin
    have hp : (1 - ε) * (ε - e * ε) ∈ I := by
      have : (1 - ε) * (ε - e * ε) = -(1 - e) * (ε ^ 2 - ε) := by ring
      rw [this]
      exact I.mul_mem_left _ hε2
    have hk := key _ h2 h1 hp
    left
    have h : e = (1 - (ε - e * ε)) - (1 - e) * (1 - ε) := by ring
    rw [h]
    exact I'.sub_mem hk (I'.mul_mem_left _ h1ε)
  · have hin : 1 - e * ε ∈ J := by
      have h' : (1 - e * ε) ^ 2 - (1 - e * ε) ∈ I := by
        have : (1 - e * ε) ^ 2 - (1 - e * ε) = (e * ε) ^ 2 - e * ε := by ring
        rw [this]
        exact he'
      exact mem_of_sq_sub_mem_of_pow_mem hLe h' hm
    have hp : (1 - ε) * (e * ε) ∈ I := by
      have : (1 - ε) * (e * ε) = -e * (ε ^ 2 - ε) := by ring
      rw [this]
      exact I.mul_mem_left _ hε2
    have hk := key _ he' hin hp
    right
    have h : 1 - e = (1 - e * ε) - e * (1 - ε) := by ring
    rw [h]
    exact I'.sub_mem hk (I'.mul_mem_left _ h1ε)

end IdempotentsUnderCoaction
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
