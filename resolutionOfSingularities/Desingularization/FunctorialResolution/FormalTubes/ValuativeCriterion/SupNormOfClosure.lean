import Desingularization.FunctorialResolution.FormalTubes.ValuativeCriterion.HahnNormBounds
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ValuativeCriterion

variable (hOF : HahnNormProperties.{u}) {k κ A : Type u} [Field k] [Field κ] [Algebra k κ] [CommRing A] [Algebra k A] {T : A}
include hOF

theorem hahnNorm_le_supNorm_of_mem_integralClosure (y : HahnArc k κ A T) (bb : Ideal A) {f : A} (hf : f ∈ integralClosureOfIdeal bb) :
    hahnNorm (y.toAlgHom f) ≤ supNorm y (bb : Set A) := by
  obtain ⟨n, c, hn, hc, heq⟩ := hf
  by_contra hlt
  rw [not_le] at hlt
  have hs0 : 0 ≤ supNorm y (bb : Set A) := supNorm_nonneg hOF y bb
  have hx0 : 0 < hahnNorm (y.toAlgHom f) := lt_of_le_of_lt hs0 hlt
  have himg : y.toAlgHom f ^ n = -∑ i ∈ Finset.range n, y.toAlgHom (c (n - i)) * y.toAlgHom f ^ i := by
    have h' := congrArg y.toAlgHom heq
    simp only [map_add, map_pow, map_sum, map_mul, map_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hsum : hahnNorm (∑ i ∈ Finset.range n, y.toAlgHom (c (n - i)) * y.toAlgHom f ^ i)
      < hahnNorm (y.toAlgHom f) ^ n := by
    apply hahnNorm_sum_lt hOF _ _ (pow_pos hx0 n)
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hahnNorm_mul hOF, hahnNorm_pow hOF]
    have hci : hahnNorm (y.toAlgHom (c (n - i))) ≤ supNorm y (bb : Set A) ^ (n - i) :=
      hahnNorm_le_supNorm_pow_of_mem_pow hOF y bb (n - i) (hc (n - i))
    have hpow : supNorm y (bb : Set A) ^ (n - i) < hahnNorm (y.toAlgHom f) ^ (n - i) :=
      pow_lt_pow_left₀ hlt hs0 (by omega)
    calc hahnNorm (y.toAlgHom (c (n - i))) * hahnNorm (y.toAlgHom f) ^ i
        ≤ supNorm y (bb : Set A) ^ (n - i) * hahnNorm (y.toAlgHom f) ^ i :=
          mul_le_mul_of_nonneg_right hci (pow_nonneg hx0.le i)
      _ < hahnNorm (y.toAlgHom f) ^ (n - i) * hahnNorm (y.toAlgHom f) ^ i :=
          mul_lt_mul_of_pos_right hpow (pow_pos hx0 i)
      _ = hahnNorm (y.toAlgHom f) ^ n := by rw [← pow_add, Nat.sub_add_cancel hin.le]
  have hn' : hahnNorm (y.toAlgHom f ^ n) = hahnNorm (y.toAlgHom f) ^ n := hahnNorm_pow hOF _ n
  rw [himg, hahnNorm_neg hOF] at hn'
  linarith

theorem supNorm_le_of_subset_integralClosure (y : HahnArc k κ A T) (aa bb : Ideal A) (h : (aa : Set A) ⊆ integralClosureOfIdeal bb) :
    supNorm y (aa : Set A) ≤ supNorm y (bb : Set A) := by
  apply supNorm_le y aa
  intro a ha
  exact hahnNorm_le_supNorm_of_mem_integralClosure hOF y bb (h ha)

end ValuativeCriterion
end Desingularization.FunctorialResolution.FormalTubes
