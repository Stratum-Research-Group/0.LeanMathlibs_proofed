import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HomogeneousProductNormEstimates
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparablePowerMembership
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GradedLayers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma residue_eq_iff (a b : stalk Q) :
    IsLocalRing.residue (stalk Q) a = IsLocalRing.residue (stalk Q) b ↔ ‖(a : Q) - b‖ < 1 := by
  have e : ((a - b : stalk Q) : Q) = (a : Q) - b := rfl
  have hab : ‖((a - b : stalk Q) : Q)‖ ≤ 1 := mem_integers.1 (a - b).2
  rw [e] at hab
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    by_contra h'
    have := (residue_ne_zero_iff (a - b)).2 (by rw [e]; exact le_antisymm hab (not_lt.1 h'))
    exact this h
  · intro h
    by_contra h'
    have := (residue_ne_zero_iff (a - b)).1 h'
    rw [e] at this
    linarith

noncomputable def compositumField (K' : Subfield Q) : Subfield (IsLocalRing.ResidueField (stalk Q)) where
  carrier := {r | ∃ a : stalk Q, (a : Q) ∈ K' ∧ IsLocalRing.residue (stalk Q) a = r}
  zero_mem' := ⟨0, K'.zero_mem, map_zero _⟩
  one_mem' := ⟨1, K'.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, K'.add_mem ha hb, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, K'.mul_mem ha hb, map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, K'.neg_mem ha, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h0 : IsLocalRing.residue (stalk Q) a = 0
    · exact ⟨0, K'.zero_mem, by rw [h0, _root_.inv_zero, map_zero]⟩
    have h1 := (residue_ne_zero_iff a).1 h0
    have hne : (a : Q) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    let b : stalk Q := ⟨(a : Q)⁻¹, mem_integers.2 (by rw [norm_inv, h1, inv_one])⟩
    refine ⟨b, K'.inv_mem ha, ?_⟩
    have hab : a * b = 1 := by ext; simp [b, hne]
    have := congrArg (IsLocalRing.residue (stalk Q)) hab
    rw [map_mul, map_one] at this
    exact (eq_inv_of_mul_eq_one_right this)

lemma mem_compositum {K' : Subfield Q} {a : stalk Q} (ha : (a : Q) ∈ K') :
    IsLocalRing.residue (stalk Q) a ∈ compositumField K' := ⟨a, ha, rfl⟩

open Polynomial in
theorem residue_succ {p : ℕ} [Fact p.Prime] [CharP Q p] (K' : Subfield Q) (x : Q) (hx : ‖x‖ ≤ 1)
    (g : Q[X]) (hg : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) (h0 : ‖g.eval x‖ < 1)
    (h1 : ‖(derivative g).eval x‖ = 1) (m : ℕ) (c₀ : Q) (hc₀ : c₀ ∈ K') (hxc : ‖x ^ p ^ m - c₀‖ < 1) :
    ∃ c ∈ K', ‖x - c‖ < 1 := by
  have hcp : CharP (IsLocalRing.ResidueField (stalk Q)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    have : ((p : stalk Q) : Q) = 0 := by simp
    have h2 : (p : stalk Q) = 0 := Subtype.ext this
    rw [← map_natCast (IsLocalRing.residue (stalk Q)) p, h2, map_zero]
  obtain ⟨gO, hgO⟩ : g ∈ lifts (stalk Q).subtype :=
    (lifts_iff_coeff_lifts g).2 fun i => ⟨⟨g.coeff i, mem_integers.2 (hg i).2⟩, rfl⟩
  have hgO' : gO.map (stalk Q).subtype = g := hgO
  let xo : stalk Q := ⟨x, mem_integers.2 hx⟩
  have ev : ∀ P : (stalk Q)[X], ((P.eval xo : stalk Q) : Q) = (P.map (stalk Q).subtype).eval x := by
    intro P
    rw [eval_map]
    exact (eval₂_at_apply (stalk Q).subtype xo).symm
  have hc0 : ‖c₀‖ ≤ 1 := by
    have : c₀ = x ^ p ^ m - (x ^ p ^ m - c₀) := by ring
    rw [this]; exact norm_sub_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hxc.le
  let co : stalk Q := ⟨c₀, mem_integers.2 hc0⟩
  have hmem := LayerInduction.mem_of_isSeparable_of_pow_mem (compositumField K') (IsLocalRing.residue (stalk Q) xo)
    (gO.map (IsLocalRing.residue (stalk Q))) (fun i => by
      rw [Polynomial.coeff_map]
      refine mem_compositum ?_
      have := congrArg (fun P => P.coeff i) hgO'
      simp only [Polynomial.coeff_map] at this
      show ((gO.coeff i : stalk Q) : Q) ∈ K'
      have e : ((gO.coeff i : stalk Q) : Q) = (stalk Q).subtype (gO.coeff i) := rfl
      rw [e, this]; exact (hg i).1)
    (by
      rw [eval_map, eval₂_at_apply, ← map_zero (IsLocalRing.residue (stalk Q)), residue_eq_iff]
      have := ev gO
      rw [hgO'] at this
      have e2 : ((xo : stalk Q) : Q) = x := rfl
      rw [show ((eval xo gO : stalk Q) : Q) - ((0 : stalk Q) : Q) = eval x g by rw [this]; simp]
      exact h0)
    (by
      rw [Polynomial.derivative_map, eval_map, eval₂_at_apply]
      intro h
      have := (residue_ne_zero_iff ((derivative gO).eval xo)).2 (by
        rw [ev, ← Polynomial.derivative_map, hgO']; exact h1)
      exact this h)
    m (by
      rw [← map_pow]
      have : IsLocalRing.residue (stalk Q) (xo ^ p ^ m) = IsLocalRing.residue (stalk Q) co := by
        rw [residue_eq_iff]; simpa [xo, co] using hxc
      rw [this]; exact mem_compositum hc₀)
  obtain ⟨c, hcK, hc⟩ := hmem
  refine ⟨c, hcK, ?_⟩
  have := (residue_eq_iff xo c).1 hc.symm
  simpa [xo] using this

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GradedLayers
