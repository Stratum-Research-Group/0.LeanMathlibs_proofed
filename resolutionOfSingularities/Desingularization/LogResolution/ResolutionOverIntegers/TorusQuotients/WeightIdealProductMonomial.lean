import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubalgebraLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialIdealLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ boundaryMonoid π R) (hm' : m' ∈ boundaryMonoid π R) :
    m * m' ∈ boundaryMonoid π R := by
  refine ⟨mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨_, b, hb⟩ := hm'.2.2 hf
  refine ⟨hfR, a + b, ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 hb
  refine Submodule.mem_span_singleton.2 ⟨c * c', ?_⟩
  rw [pow_add, ← hc, ← hc']
  simp only [Algebra.smul_def, map_mul]; ring

theorem isMonomialIdealAt_idealMul {π I J : IdealSheaf k K} {R : Subalgebra k K} (hI : IsMonomialIdealAt π I R) (hJ : IsMonomialIdealAt π J R) :
    IsMonomialIdealAt π (idealMul I J) R := by
  unfold IsMonomialIdealAt idealMul
  apply Set.Subset.antisymm
  · rw [spanIn, spanIn, SetLike.coe_subset_coe, Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ Submodule.span R (I R ∩ boundaryMonoid π R) := by
      have := ha; rw [hI] at this; exact this
    have hb' : b ∈ Submodule.span R (J R ∩ boundaryMonoid π R) := by
      have := hb; rw [hJ] at this; exact this
    clear ha hb
    have hgen : ∀ m ∈ I R ∩ boundaryMonoid π R, ∀ m' ∈ J R ∩ boundaryMonoid π R, m * m' ∈
        (Submodule.span R (spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} ∩ boundaryMonoid π R) : Set K) := by
      intro m hm m' hm'
      exact Submodule.subset_span ⟨Submodule.subset_span ⟨m, hm.1, m', hm'.1, rfl⟩, mul_mem_boundaryMonoid hm.2 hm'.2⟩
    induction ha' using Submodule.span_induction with
    | mem m hm =>
      induction hb' using Submodule.span_induction with
      | mem m' hm' => exact hgen m hm m' hm'
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy =>
        rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  · rw [spanIn, spanIn, SetLike.coe_subset_coe, Submodule.span_le]
    exact fun x hx => hx.1

theorem isMonomialIdealAt_spanIn_one {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) :
    IsMonomialIdealAt π (fun R => spanIn R {1}) R := by
  show spanIn R {1} = spanIn R (spanIn R {1} ∩ boundaryMonoid π R)
  have h1 : (1 : K) ∈ boundaryMonoid π R := ⟨one_mem _, one_ne_zero, fun f hf =>
    ⟨hπ hf, 0, by rw [pow_zero]; exact Submodule.subset_span rfl⟩⟩
  apply Set.Subset.antisymm
  · rw [spanIn, spanIn, SetLike.coe_subset_coe, Submodule.span_le]
    rintro x rfl
    exact Submodule.subset_span ⟨Submodule.subset_span rfl, h1⟩
  · rw [spanIn, spanIn, SetLike.coe_subset_coe, Submodule.span_le]
    exact fun x hx => hx.1

theorem subset_radicalIn_of_isMonomialIdealAt {π J : IdealSheaf k K} {R : Subalgebra k K} (hJ : IsMonomialIdealAt π J R) {f : K} (hf : f ∈ J R)
    (hf0 : f ≠ 0) : π R ⊆ radicalIn R (J R) := by
  have hne : (J R ∩ boundaryMonoid π R).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hJ, hcon] at hf
    simp [spanIn] at hf
    exact hf0 hf
  obtain ⟨m, hmJ, hmM⟩ := hne
  intro g hg
  obtain ⟨hgR, n, hn⟩ := hmM.2.2 hg
  refine ⟨hgR, n, ?_⟩
  exact Submodule.span_mono (Set.singleton_subset_iff.2 hmJ) hn

end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem weightIdealProduct_induction {j : ℕ} (G : TorusGrading k K' (j + 1)) (r : ℕ) (P : IdealSheaf k K' → Prop)
    (hb : P (fun R => spanIn R {1})) (hs : ∀ (l : ℕ) (J : IdealSheaf k K'), P J → P (idealMul (weightIdeal G l) J)) : P (weightIdealProduct G r) := by
  unfold weightIdealProduct
  induction List.range r with
  | nil => exact hb
  | cons a t ih => exact hs a _ ih

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialIdealLocalization
