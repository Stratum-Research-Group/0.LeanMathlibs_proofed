import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PerronRefinement
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartRingAdicTopology
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
open scoped NNReal
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData

variable {p : ℕ} [Fact p.Prime]

theorem isPBasis_residue_of_valuation_indep_span {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {A : Type u} [CommRing A] [IsLocalRing A]
    (φ : A →+* Ω) (hdom : ∀ f : A, w (φ f) ≤ 1 ∧ (f ∈ maximalIdeal A ↔ w (φ f) < 1)) {s : ℕ} (W : Fin s → A)
    (hInd : ∀ a : (Fin s → Fin p) → A, (∃ I, w (φ (a I)) = 1) →
      w (φ (∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p)) = 1)
    (hSpan : ∀ f : A, ∃ a : (Fin s → Fin p) → A, w (φ (f - ∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p)) < 1) :
    ThickLocalUniformization.IsPBasis p (fun k => residue A (W k)) := by
  classical
  have hpm : ((p : ℕ) : A) ∈ maximalIdeal A := by
    rw [(hdom _).2, map_natCast, CharP.cast_eq_zero, map_zero]; exact zero_lt_one
  have : CharP (ResidueField A) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    have : residue A ((p : ℕ) : A) = 0 := (residue_eq_zero_iff _).2 hpm
    simpa using this
  have hres : ∀ a : (Fin s → Fin p) → A, residue A (∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p) =
      ∑ I, (∏ k, residue A (W k) ^ (I k : ℕ)) * residue A (a I) ^ p := by
    intro a; simp [map_sum, map_prod, map_pow, map_mul]
  intro f
  obtain ⟨g, rfl⟩ := residue_surjective f
  obtain ⟨a, ha⟩ := hSpan g
  have hmem : g - ∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p ∈ maximalIdeal A := (hdom _).2.2 ha
  have hg : residue A g = ∑ I, (∏ k, residue A (W k) ^ (I k : ℕ)) * residue A (a I) ^ p := by
    rw [← hres, ← sub_eq_zero, ← map_sub]; exact (residue_eq_zero_iff _).2 hmem
  refine ⟨fun I => residue A (a I), hg, fun b hb => ?_⟩
  funext I
  have hsurj := fun I => residue_surjective (b I - residue A (a I))
  choose d hd using hsurj
  have hsum : residue A (∑ J, (∏ k, W k ^ (J k : ℕ)) * d J ^ p) = 0 := by
    rw [hres]; simp_rw [hd, sub_pow_char]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← hg, sub_self]
  have hm : ∑ J, (∏ k, W k ^ (J k : ℕ)) * d J ^ p ∈ maximalIdeal A := (residue_eq_zero_iff _).1 hsum
  have hall : ∀ J, d J ∈ maximalIdeal A := by
    by_contra hc
    push Not at hc
    obtain ⟨J, hJ⟩ := hc
    have h1 : w (φ (d J)) = 1 := by
      rcases lt_or_eq_of_le (hdom (d J)).1 with h | h
      · exact absurd ((hdom _).2.2 h) hJ
      · exact h
    have := hInd d ⟨J, h1⟩
    have h2 := (hdom _).2.1 hm
    rw [this] at h2; exact lt_irrefl _ h2
  have := hd I
  rw [(residue_eq_zero_iff _).2 (hall I)] at this
  exact (sub_eq_zero.1 this.symm)

variable (p)

def chartSubalgebra {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {l : IntermediateField κ Ω}
    (S : CoordinateChart p w κ l) : Subalgebra κ Ω := S.S.map l.val

noncomputable def chartRingEquivImage {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω}
    {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) : S.S ≃ₐ[κ] chartSubalgebra p S :=
  Subalgebra.equivMapOfInjective S.S l.val (fun a b h => Subtype.ext h)

theorem coe_chartRingEquivImage {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω}
    {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (z : S.S) : ((chartRingEquivImage p S z : chartSubalgebra p S) : Ω) = ((z : l) : Ω) := rfl

variable {p}

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {l : IntermediateField κ Ω}
  (S : CoordinateChart p w κ l)

theorem isRegularLocalRing_chartSubalgebra : IsRegularLocalRing (chartSubalgebra p S) := by
  obtain ⟨h, -⟩ := S.regm
  exact IsRegularLocalRing.of_ringEquiv (chartRingEquivImage p S).toRingEquiv

theorem essFiniteType_chartSubalgebra : Algebra.EssFiniteType κ (chartSubalgebra p S) := by
  obtain ⟨_, h, -⟩ := S.regm
  exact (Algebra.EssFiniteType.iff_of_algEquiv (chartRingEquivImage p S)).1 h

theorem valuation_le_one_and_mem_maximalIdeal_iff [IsLocalRing (chartSubalgebra p S)] : ∀ f : chartSubalgebra p S, w (f : Ω) ≤ 1 ∧ (f ∈ maximalIdeal (chartSubalgebra p S) ↔ w (f : Ω) < 1) := by
  obtain ⟨hreg, -, -, h1, h2, -⟩ := S.regm
  intro f
  have hf : f = chartRingEquivImage p S ((chartRingEquivImage p S).symm f) := ((chartRingEquivImage p S).apply_symm_apply f).symm
  have hc : (f : Ω) = ((((chartRingEquivImage p S).symm f : S.S) : l) : Ω) := congrArg Subtype.val hf
  refine ⟨by rw [hc]; exact h1 _, ?_⟩
  rw [hc, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have := h2 ((chartRingEquivImage p S).symm f)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at this
  exact (not_congr (isUnit_map_iff (chartRingEquivImage p S).symm f)).symm.trans this

theorem span_coords_eq_maximalIdeal_and_ringKrullDim_eq [IsLocalRing (chartSubalgebra p S)] :
    Ideal.span (Set.range (Fin.append (fun i => chartRingEquivImage p S (S.x i)) (fun i => chartRingEquivImage p S (S.y i)))) =
      maximalIdeal (chartSubalgebra p S) ∧
    ringKrullDim (chartSubalgebra p S) = (Desingularization.rationalRank (Desingularization.restrict w l) : WithBot ℕ∞) + (S.c : WithBot ℕ∞) := by
  obtain ⟨hreg, -, -, -, -, hsp, hdim⟩ := S.regm
  have happ : Fin.append (fun i => chartRingEquivImage p S (S.x i)) (fun i => chartRingEquivImage p S (S.y i)) =
      (chartRingEquivImage p S) ∘ Fin.append S.x S.y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  refine ⟨?_, ?_⟩
  · rw [happ, Set.range_comp]
    have e1 := Ideal.map_span (chartRingEquivImage p S).toRingEquiv (Set.range (Fin.append S.x S.y))
    have e2 : (chartRingEquivImage p S).toRingEquiv '' Set.range (Fin.append S.x S.y) =
        (chartRingEquivImage p S) '' Set.range (Fin.append S.x S.y) := rfl
    rw [← e2, ← e1, hsp]
    exact map_ringEquiv_maximalIdeal (chartRingEquivImage p S).toRingEquiv
  · rw [← ringKrullDim_eq_of_ringEquiv (chartRingEquivImage p S).toRingEquiv, hdim]
    push_cast; rfl

theorem isPBasis_residue_residueCoord [IsLocalRing (chartSubalgebra p S)] :
    ThickLocalUniformization.IsPBasis p (fun k => residue (chartSubalgebra p S) (chartRingEquivImage p S (S.W k))) := by
  have hdom := valuation_le_one_and_mem_maximalIdeal_iff S
  refine isPBasis_residue_of_valuation_indep_span w (chartSubalgebra p S).val.toRingHom hdom _ ?_ ?_
  · intro a ⟨I, hI⟩
    set a' : (Fin S.s → Fin p) → S.S := fun J => (chartRingEquivImage p S).symm (a J)
    have ha : ∀ J, a J = chartRingEquivImage p S (a' J) := fun J => ((chartRingEquivImage p S).apply_symm_apply (a J)).symm
    have hsum : (∑ J, (∏ k, (chartRingEquivImage p S (S.W k)) ^ (J k : ℕ)) * a J ^ p) =
        chartRingEquivImage p S (∑ J, (∏ k, S.W k ^ (J k : ℕ)) * a' J ^ p) := by
      simp only [ha, map_sum, map_mul, map_prod, map_pow]
    have h := S.resInd a' ⟨I, by rw [ha I] at hI; exact hI⟩
    rw [hsum]
    convert h using 2
    rw [show ∀ z : l, Desingularization.restrict w l z = w (z : Ω) from fun _ => rfl,
      show ∀ z : S.S, (chartSubalgebra p S).val.toRingHom (chartRingEquivImage p S z) = ((z : l) : Ω) from fun _ => rfl]
    push_cast; rfl
  · intro f
    obtain ⟨a', ha'⟩ := S.resSpan ((chartRingEquivImage p S).symm f)
    refine ⟨fun J => chartRingEquivImage p S (a' J), ?_⟩
    have hf : f = chartRingEquivImage p S ((chartRingEquivImage p S).symm f) := ((chartRingEquivImage p S).apply_symm_apply f).symm
    have hsum : f - (∑ J, (∏ k, (chartRingEquivImage p S (S.W k)) ^ (J k : ℕ)) * chartRingEquivImage p S (a' J) ^ p) =
        chartRingEquivImage p S ((chartRingEquivImage p S).symm f - ∑ J, (∏ k, S.W k ^ (J k : ℕ)) * a' J ^ p) := by
      conv_lhs => rw [hf]
      simp only [map_sub, map_sum, map_mul, map_prod, map_pow]
    rw [hsum]
    convert ha' using 2
    rw [show ∀ z : l, Desingularization.restrict w l z = w (z : Ω) from fun _ => rfl,
      show ∀ z : S.S, (chartSubalgebra p S).val.toRingHom (chartRingEquivImage p S z) = ((z : l) : Ω) from fun _ => rfl]
    push_cast; rfl

theorem multiplicativelyIndependentValues_boundaryCoord : Desingularization.MultiplicativelyIndependentValues w (fun i => ((chartRingEquivImage p S (S.x i) : chartSubalgebra p S) : Ω)) := by
  obtain ⟨-, hv, -⟩ := S.chart
  refine ⟨fun i h => hv.1 i (Subtype.ext h), fun a ha => hv.2 a ha⟩

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {l : IntermediateField κ Ω}

noncomputable def dataOfChart (S : CoordinateChart p w κ l) (κ₀ : Subfield Ω) {N : ℕ} (τ : Fin N → Ω) (htriv : IsTriviallyValued w κ)
    (hres : (∀ a : κ₀, ∃ b : κ, w ((a : Ω) - b) < 1) ∧ ∀ b : κ, ∃ a : κ₀, w ((a : Ω) - b) < 1)
    (hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l))
    (hinv : ∀ f ∈ adicCompletion w S.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w S.ambientSubring) ∧
      (∏ i, S.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p) : RegularLocalChartData p w κ₀ τ where
  κ'' := κ
  R := chartSubalgebra p S
  r := Desingularization.rationalRank (Desingularization.restrict w l)
  c := S.c
  x i := chartRingEquivImage p S (S.x i)
  y i := chartRingEquivImage p S (S.y i)
  triv := htriv
  res := hres
  reg := isRegularLocalRing_chartSubalgebra S
  eft := essFiniteType_chartSubalgebra S
  dom := by letI := (isRegularLocalRing_chartSubalgebra S).toIsLocalRing; exact valuation_le_one_and_mem_maximalIdeal_iff S
  rsp := by letI := (isRegularLocalRing_chartSubalgebra S).toIsLocalRing; exact span_coords_eq_maximalIdeal_and_ringKrullDim_eq S
  s := S.s
  W k := chartRingEquivImage p S (S.W k)
  resP := by letI := (isRegularLocalRing_chartSubalgebra S).toIsLocalRing; exact isPBasis_residue_residueCoord S
  rpos := hr
  val := multiplicativelyIndependentValues_boundaryCoord S
  inv := hinv

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem forall_exists_valuation_sub_lt_one_of_ringEquiv {κ₀ κ : Subfield Ω} (ι : κ₀ ≃+* κ) {ρ : ℝ≥0} (hρ : ρ < 1)
    (hι : ∀ a : κ₀, w (((ι a : κ) : Ω) - a) ≤ ρ) :
    (∀ a : κ₀, ∃ b : κ, w ((a : Ω) - b) < 1) ∧ ∀ b : κ, ∃ a : κ₀, w ((a : Ω) - b) < 1 := by
  refine ⟨fun a => ⟨ι a, ?_⟩, fun b => ⟨ι.symm b, ?_⟩⟩
  · rw [← Valuation.map_neg, neg_sub]; exact lt_of_le_of_lt (hι a) hρ
  · have h := hι (ι.symm b)
    rw [ι.apply_symm_apply] at h
    rw [← Valuation.map_neg, neg_sub]; exact lt_of_le_of_lt h hρ

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData
