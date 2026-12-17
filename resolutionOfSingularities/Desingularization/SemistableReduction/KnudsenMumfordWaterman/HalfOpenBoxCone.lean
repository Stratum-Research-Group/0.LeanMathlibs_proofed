import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes
namespace FiniteConeCoordinates

variable {k k' : ℕ}

theorem zero_mem_finiteCone (S : Finset (RatVec k)) : (0 : RatVec k) ∈ finiteCone S :=
  ⟨0, fun _ => le_rfl, by simp⟩

theorem halfOpenBox_subset_finiteCone {S : Finset (RatVec k)} : halfOpenBox S ⊆ finiteCone S := by
  rintro x ⟨a, ha, hx⟩
  exact ⟨a, fun v => (ha v).1, hx⟩

theorem sum_ite_mem_smul_eq {S T : Finset (RatVec k)} (h : S ⊆ T) (a : RatVec k → ℚ) :
    ∑ v ∈ T, (if v ∈ S then a v else 0) • v = ∑ v ∈ S, a v • v := by
  rw [← Finset.sum_subset h (f := fun v => (if v ∈ S then a v else 0) • v) (fun v _ hv => by simp [hv])]
  exact Finset.sum_congr rfl (fun v hv => by simp [hv])

theorem finiteCone_mono {S T : Finset (RatVec k)} (h : S ⊆ T) : finiteCone S ⊆ finiteCone T := by
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun v => if v ∈ S then a v else 0, fun v => ?_, (sum_ite_mem_smul_eq h a).symm⟩
  dsimp only
  split_ifs
  · exact ha v
  · exact le_rfl

theorem halfOpenBox_mono {S T : Finset (RatVec k)} (h : S ⊆ T) : halfOpenBox S ⊆ halfOpenBox T := by
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun v => if v ∈ S then a v else 0, fun v => ?_, (sum_ite_mem_smul_eq h a).symm⟩
  dsimp only
  split_ifs
  · exact ha v
  · exact ⟨le_rfl, zero_lt_one⟩

theorem coeff_eq_of_sum_smul_eq {S : Finset (RatVec k)} (hS : IsLinearIndep S) {a b : RatVec k → ℚ}
    (h : ∑ v ∈ S, a v • v = ∑ v ∈ S, b v • v) : ∀ v ∈ S, a v = b v := by
  have := linearIndepOn_finset_iff.1 hS (fun v => a v - b v)
    (by simp only [id, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact fun v hv => sub_eq_zero.1 (this v hv)

theorem mem_halfOpenBox_of_mem_finiteCone_of_subset {ω ρ : Finset (RatVec k)} (hρ : IsLinearIndep ρ) (h : ω ⊆ ρ) {x : RatVec k} (hx : x ∈ halfOpenBox ρ)
    (hc : x ∈ finiteCone ω) : x ∈ halfOpenBox ω := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hbx⟩ := hc
  rw [← sum_ite_mem_smul_eq h b] at hbx
  have he := coeff_eq_of_sum_smul_eq hρ hbx
  refine ⟨a, ha, ?_⟩
  rw [← sum_ite_mem_smul_eq h a]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  by_cases hvω : v ∈ ω
  · simp [hvω]
  · have := he v hv
    simp only [hvω, if_false] at this
    simp [hvω, this]

theorem map_sum_smul_eq_sum_image (g : RatVec k →ₗ[ℚ] RatVec k') (hg : Function.Injective g) (S : Finset (RatVec k))
    (a : RatVec k → ℚ) :
    g (∑ v ∈ S, a v • v) = ∑ w ∈ S.image g, a (Function.invFun g w) • w := by
  rw [Finset.sum_image (fun x _ y _ h => hg h), map_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [map_smul, Function.leftInverse_invFun hg v]

theorem halfOpenBox_image (g : RatVec k →ₗ[ℚ] RatVec k') (hg : Function.Injective g) (S : Finset (RatVec k)) :
    halfOpenBox (S.image g) = g '' halfOpenBox S := by
  ext q
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨∑ v ∈ S, b (g v) • v, ⟨fun v => b (g v), fun v => hb _, rfl⟩, ?_⟩
    rw [map_sum, Finset.sum_image (fun x _ y _ h => hg h)]
    exact Finset.sum_congr rfl (fun v _ => by rw [map_smul])
  · rintro ⟨m, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨fun w => a (Function.invFun g w), fun w => ha _, map_sum_smul_eq_sum_image g hg S a⟩

theorem map_mem_finiteCone_image (g : RatVec k →ₗ[ℚ] RatVec k') (hg : Function.Injective g) (S : Finset (RatVec k))
    {p : RatVec k} (hp : p ∈ finiteCone S) : g p ∈ finiteCone (S.image g) := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨fun w => a (Function.invFun g w), fun w => ha _, map_sum_smul_eq_sum_image g hg S a⟩

end FiniteConeCoordinates
end Desingularization.SemistableReduction.RationalConeComplexes
