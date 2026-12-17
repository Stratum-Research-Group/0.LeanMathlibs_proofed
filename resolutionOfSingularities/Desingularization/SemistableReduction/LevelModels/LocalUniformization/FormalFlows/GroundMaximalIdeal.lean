import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EmbeddingToChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ChartExtension
namespace FieldRangeTransport
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_algebraMap_groundValuationRing_le_one (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) : ‖algebraMap k Ω (c : k)‖ ≤ 1 := by
  have h : ‖algebraMap k Ω (c : k)‖₊ ≤ 1 := c.2
  exact_mod_cast h

theorem norm_le_one_of_mem_adjoin {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω)
    (s : Set L) (hs : ∀ h ∈ s, ‖φ h‖ ≤ 1) : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) s, ‖φ y‖ ≤ 1 := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    have e : φ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) L r) = algebraMap k Ω (r : k) := φ.commutes (r : k)
    rw [e]
    exact norm_algebraMap_groundValuationRing_le_one r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul, norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy

variable (k Ω) in
def groundMaximalIdeal : Ideal (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) where
  carrier := {c | ‖algebraMap k Ω (c : k)‖ < 1}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, Subring.coe_add, map_add] at hx hy ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul, norm_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_algebraMap_groundValuationRing_le_one c)) hx

theorem groundMaximalIdeal_isMaximal : (groundMaximalIdeal k Ω).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have h' : ‖algebraMap k Ω ((1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) : k)‖ < 1 := h
    simp at h'
  · have hx' : ¬ ‖algebraMap k Ω (x : k)‖ < 1 := hx
    have hx1 : ‖algebraMap k Ω (x : k)‖ = 1 := le_antisymm (norm_algebraMap_groundValuationRing_le_one x) (not_lt.1 hx')
    have hx0 : (x : k) ≠ 0 := fun h0 => by
      rw [h0, map_zero, norm_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : k)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) := by
      show ‖algebraMap k Ω (x : k)⁻¹‖₊ ≤ 1
      have h2 : ‖algebraMap k Ω (x : k)‖₊ = 1 := NNReal.eq hx1
      rw [map_inv₀, nnnorm_inv, h2, inv_one]
    have h3 : (1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) = ⟨(x : k)⁻¹, hinv⟩ * x := Subtype.ext (by simp [hx0])
    rw [h3]
    exact J.mul_mem_left _ hxJ

theorem norm_aeval_le_one {L : IntermediateField k Ω} (ψ : L →ₐ[k] Ω) (H₀ : Finset L) (h1 : ∀ h ∈ H₀, ‖ψ h‖ ≤ 1)
    (q : MvPolynomial H₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) : ‖ψ (aeval (fun h : H₀ => (h : L)) q)‖ ≤ 1 := by
  refine norm_le_one_of_mem_adjoin ψ (H₀ : Set L) (fun h hh => h1 h (Finset.mem_coe.1 hh)) _ ?_
  have e : Set.range (fun h : H₀ => (h : L)) = (H₀ : Set L) := by ext x; simp
  rw [← e, Algebra.adjoin_range_eq_range_aeval]
  exact AlgHom.mem_range_self _ q

def aevalNormLtOneIdeal {L : IntermediateField k Ω} (ψ : L →ₐ[k] Ω) (H₀ : Finset L) (h1 : ∀ h ∈ H₀, ‖ψ h‖ ≤ 1) :
    Ideal (MvPolynomial H₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) where
  carrier := {q | ‖ψ (aeval (fun h : H₀ => (h : L)) q)‖ < 1}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_aeval_le_one ψ H₀ h1 c)) hx

theorem mem_aevalNormLtOneIdeal_of_coeff_mem {L : IntermediateField k Ω} (ψ : L →ₐ[k] Ω) (H₀ : Finset L) (h1 : ∀ h ∈ H₀, ‖ψ h‖ ≤ 1)
    (r : MvPolynomial H₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (hr : ∀ a, r.coeff a ∈ groundMaximalIdeal k Ω) : r ∈ aevalNormLtOneIdeal ψ H₀ h1 := by
  rw [r.as_sum]
  refine Ideal.sum_mem _ fun a _ => ?_
  have e0 : MvPolynomial.monomial a (r.coeff a) = MvPolynomial.C (r.coeff a) * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [e0]
  refine Ideal.mul_mem_right _ _ ?_
  show ‖ψ (aeval (fun h : H₀ => (h : L)) (MvPolynomial.C (r.coeff a)))‖ < 1
  rw [MvPolynomial.aeval_C]
  have e : ψ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) L (r.coeff a)) =
      algebraMap k Ω ((r.coeff a : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) : k) :=
    ψ.commutes _
  rw [e]
  exact hr a

theorem exists_finset_norm_lt_one_of_norm_eq {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (H₀ : Finset L)
    (h1 : ∀ h ∈ H₀, ‖φ h‖ ≤ 1) (T : Finset Ω) (hT : ∀ t ∈ T, ∃ y : L, φ y = t) :
    ∃ H : Finset L, H₀ ⊆ H ∧ (∀ t ∈ T, ∃ h ∈ H, φ h = t) ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖φ h‖) →
      ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L), ‖φ y‖ < 1 → ‖ϑ y‖ < 1 := by
  classical
  haveI := groundMaximalIdeal_isMaximal (k := k) (Ω := Ω)
  letI : Field (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) ⧸ groundMaximalIdeal k Ω) := Ideal.Quotient.field _
  obtain ⟨π, hπ⟩ : ∃ π : MvPolynomial H₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) →+*
      MvPolynomial H₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω) ⧸ groundMaximalIdeal k Ω),
      π = MvPolynomial.map (Ideal.Quotient.mk (groundMaximalIdeal k Ω)) := ⟨_, rfl⟩
  have hsurj : Function.Surjective π := by
    rw [hπ]
    exact MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hfg : (Ideal.map π (aevalNormLtOneIdeal φ H₀ h1)).FG := IsNoetherian.noetherian _
  obtain ⟨G', hG's, hG'e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  have hpre : ∀ x ∈ G', ∃ q, q ∈ aevalNormLtOneIdeal φ H₀ h1 ∧ π q = x := fun x hx => hG's hx
  choose! pre hpreJ hpreπ using hpre
  choose! g hg using hT
  refine ⟨H₀ ∪ G'.image (fun x => aeval (fun h : H₀ => (h : L)) (pre x)) ∪ T.image g, ?_, ?_, ?_⟩
  · intro h hh
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hh)
  · intro t ht
    exact ⟨g t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), hg t ht⟩
  · intro ϑ hϑ y hy hy1
    have h1ϑ : ∀ h ∈ H₀, ‖ϑ h‖ ≤ 1 := fun h hh => by
      rw [hϑ h (Finset.mem_union_left _ (Finset.mem_union_left _ hh))]
      exact h1 h hh
    have e : Set.range (fun h : H₀ => (h : L)) = (H₀ : Set L) := by ext x; simp
    rw [← e, Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨q, rfl⟩ := hy
    have hq : q ∈ aevalNormLtOneIdeal φ H₀ h1 := hy1
    have hle : Ideal.span ((G'.image pre : Finset _) : Set _) ≤ aevalNormLtOneIdeal ϑ H₀ h1ϑ := by
      refine Ideal.span_le.2 fun r hr => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
      show ‖ϑ (aeval (fun h : H₀ => (h : L)) (pre x))‖ < 1
      rw [hϑ _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x => aeval (fun h : H₀ => (h : L)) (pre x)) hx)))]
      exact hpreJ x hx
    have hπq : π q ∈ Ideal.map π (Ideal.span ((G'.image pre : Finset _) : Set _)) := by
      have h2 : π q ∈ Ideal.map π (aevalNormLtOneIdeal φ H₀ h1) := Ideal.mem_map_of_mem π hq
      have h3 : Ideal.map π (aevalNormLtOneIdeal φ H₀ h1) = Ideal.span (G' : Set _) := hG'e
      rw [h3] at h2
      refine (Ideal.span_le.2 fun x hx => ?_) h2
      have hx' : x ∈ G' := Finset.mem_coe.1 hx
      have h4 : π (pre x) ∈ Ideal.map π (Ideal.span ((G'.image pre : Finset _) : Set _)) :=
        Ideal.mem_map_of_mem π (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx')))
      rw [hpreπ x hx'] at h4
      exact h4
    obtain ⟨q', hq', hqq⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).1 hπq
    have hker : q - q' ∈ aevalNormLtOneIdeal ϑ H₀ h1ϑ := mem_aevalNormLtOneIdeal_of_coeff_mem ϑ H₀ h1ϑ _ fun a => by
      have h5 : π (q - q') = 0 := by rw [map_sub, hqq, sub_self]
      rw [hπ] at h5
      have h6 := congrArg (MvPolynomial.coeff a) h5
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at h6
      exact Ideal.Quotient.eq_zero_iff_mem.1 h6
    have h8 := (aevalNormLtOneIdeal ϑ H₀ h1ϑ).add_mem hker (hle hq')
    rw [sub_add_cancel] at h8
    exact h8

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem exists_eq_div_of_mem_productChartRing {B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {L : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) L)
    (hR : (R.R : Set Ω) = localizationAtCenter (normValuation Ω) B₀) {M : ℕ} (d : Fin M → Ω) {u : Ω} (hu : u ∈ productChartRing R d) :
    ∃ p q : MvPolynomial (Fin M) B₀, ‖evalAlgHom B₀ d q‖ = 1 ∧ u = evalAlgHom B₀ d p / evalAlgHom B₀ d q := by
  obtain ⟨pg, ph, hh, rfl⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra hu
  have hc : ∀ (pp : MvPolynomial (Fin M) R.R) α, ∃ g h : B₀, ‖B₀.val h‖ = 1 ∧
      ((pp.coeff α : R.R) : Ω) = B₀.val g / B₀.val h := by
    intro pp α
    have hm : ((pp.coeff α : R.R) : Ω) ∈ localizationAtCenter (normValuation Ω) B₀ := by
      rw [← hR]
      exact (pp.coeff α).2
    obtain ⟨g, hg, h, hh', w1, e⟩ := hm
    exact ⟨⟨g, hg⟩, ⟨h, hh'⟩, norm_eq_one_of_normValuation_eq_one w1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_evalMovedHom_eq_mul_evalAlgHom d B₀.val pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_evalMovedHom_eq_mul_evalAlgHom d B₀.val ph (hc ph)
  rw [← evalAlgHom_eq_evalMovedHom_val] at hp hq
  have n1 : ((e1 : B₀) : Ω) ≠ 0 := ne_zero_of_norm_eq_one he1
  have n2 : ((e2 : B₀) : Ω) ≠ 0 := ne_zero_of_norm_eq_one he2
  have nh : evalAlgHom R.R d ph ≠ 0 := ne_zero_of_norm_eq_one hh
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, ?_, ?_⟩
  · rw [map_mul, evalAlgHom_C, hq, norm_mul, norm_mul]
    have h1' : ‖((e1 : B₀) : Ω)‖ = 1 := he1
    rw [he2, hh, h1']
    norm_num
  · rw [map_mul, map_mul, evalAlgHom_C, evalAlgHom_C, hp, hq]
    simp only [Subalgebra.coe_val]
    field_simp

end
end FieldRangeTransport
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
