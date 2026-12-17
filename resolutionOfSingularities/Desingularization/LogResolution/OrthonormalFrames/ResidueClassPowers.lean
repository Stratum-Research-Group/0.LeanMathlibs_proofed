import Desingularization.LogResolution.OrthonormalFrames.UltrametricPolynomialEstimates
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.PowerSeriesOrder.SimpleRootPowMem
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma residue_eq_iff_norm_sub_lt_one (a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) :
    IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) b ↔ ‖(a : Q) - b‖ < 1 := by
  have e : ((a - b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = (a : Q) - b := rfl
  have hab : ‖((a - b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (a - b).2
  rw [e] at hab
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    by_contra h'
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (a - b)).2 (by rw [e]; exact le_antisymm hab (not_lt.1 h'))
    exact this h
  · intro h
    by_contra h'
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (a - b)).1 h'
    rw [e] at this
    linarith

noncomputable def residueSubfield (K' : Subfield Q) : Subfield (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) where
  carrier := {r | ∃ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q, (a : Q) ∈ K' ∧ IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a = r}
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
    by_cases h0 : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a = 0
    · exact ⟨0, K'.zero_mem, by rw [h0, _root_.inv_zero, map_zero]⟩
    have h1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 h0
    have hne : (a : Q) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    let b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨(a : Q)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [norm_inv, h1, inv_one])⟩
    refine ⟨b, K'.inv_mem ha, ?_⟩
    have hab : a * b = 1 := by ext; simp [b, hne]
    have := congrArg (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) hab
    rw [map_mul, map_one] at this
    exact (eq_inv_of_mul_eq_one_right this)

lemma residue_mem_residueSubfield {K' : Subfield Q} {a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q} (ha : (a : Q) ∈ K') :
    IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a ∈ residueSubfield K' := ⟨a, ha, rfl⟩

open Polynomial in
theorem exists_norm_sub_lt_one_of_norm_pow_sub_lt_one {p : ℕ} [Fact p.Prime] [CharP Q p] (K' : Subfield Q) (x : Q) (hx : ‖x‖ ≤ 1)
    (g : Q[X]) (hg : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) (h0 : ‖g.eval x‖ < 1)
    (h1 : ‖(derivative g).eval x‖ = 1) (m : ℕ) (c₀ : Q) (hc₀ : c₀ ∈ K') (hxc : ‖x ^ p ^ m - c₀‖ < 1) :
    ∃ c ∈ K', ‖x - c‖ < 1 := by
  have hcp : CharP (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    have : ((p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = 0 := by simp
    have h2 : (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) = 0 := Subtype.ext this
    rw [← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) p, h2, map_zero]
  obtain ⟨gO, hgO⟩ : g ∈ lifts (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype :=
    (lifts_iff_coeff_lifts g).2 fun i => ⟨⟨g.coeff i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hg i).2⟩, rfl⟩
  have hgO' : gO.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype = g := hgO
  let xo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩
  have ev : ∀ P : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)[X], ((P.eval xo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = (P.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype).eval x := by
    intro P
    rw [eval_map]
    exact (eval₂_at_apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype xo).symm
  have hc0 : ‖c₀‖ ≤ 1 := by
    have : c₀ = x ^ p ^ m - (x ^ p ^ m - c₀) := by ring
    rw [this]; exact norm_sub_le_of_norm_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hxc.le
  let co : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨c₀, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hc0⟩
  have hmem := Desingularization.FiniteGeneration.AlgebraicIndependenceBounds.mem_of_isSimpleRoot_of_pow_mem (residueSubfield K') (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) xo)
    (gO.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))) (fun i => by
      rw [Polynomial.coeff_map]
      refine residue_mem_residueSubfield ?_
      have := congrArg (fun P => P.coeff i) hgO'
      simp only [Polynomial.coeff_map] at this
      show ((gO.coeff i : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) ∈ K'
      have e : ((gO.coeff i : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype (gO.coeff i) := rfl
      rw [e, this]; exact (hg i).1)
    (by
      rw [eval_map, eval₂_at_apply, ← map_zero (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)), residue_eq_iff_norm_sub_lt_one]
      have := ev gO
      rw [hgO'] at this
      rw [show ((eval xo gO : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) - ((0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = eval x g by rw [this]; simp]
      exact h0)
    (by
      rw [Polynomial.derivative_map, eval_map, eval₂_at_apply]
      intro h
      have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one ((derivative gO).eval xo)).2 (by
        rw [ev, ← Polynomial.derivative_map, hgO']; exact h1)
      exact this h)
    m (by
      rw [← map_pow]
      have : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) (xo ^ p ^ m) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) co := by
        rw [residue_eq_iff_norm_sub_lt_one]; simpa [xo, co] using hxc
      rw [this]; exact residue_mem_residueSubfield hc₀)
  obtain ⟨c, hcK, hc⟩ := hmem
  refine ⟨c, hcK, ?_⟩
  have := (residue_eq_iff_norm_sub_lt_one xo c).1 hc.symm
  simpa [xo] using this

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
