import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.SeparatingElement
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ChainRule
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev stalk (P : Type u) [NormedField P] [IsUltrametricDist P] : ValuationSubring P :=
  (NormedField.valuation (K := P)).valuationSubring

lemma mem_integers {x : P} : x ∈ stalk P ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

lemma isUnit_integers_iff (x : stalk P) : IsUnit x ↔ ‖(x : P)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : stalk P) : P)‖ ≤ 1 := mem_integers.1 (w : stalk P).2
    have h2 : ‖((w⁻¹ : (stalk P)ˣ) : stalk P).1‖ ≤ 1 := mem_integers.1 ((w⁻¹ : (stalk P)ˣ) : stalk P).2
    have h3 : ((w : stalk P) : P) * ((w⁻¹ : (stalk P)ˣ) : stalk P) = 1 := by
      exact congrArg Subtype.val (Units.mul_inv w)
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : stalk P) : P), norm_nonneg (((w⁻¹ : (stalk P)ˣ) : stalk P) : P)]
  · intro h
    have hx : (x : P) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    let y : stalk P := ⟨(x : P)⁻¹, mem_integers.2 (by rw [norm_inv, h, inv_one])⟩
    have hxy : x * y = 1 := by ext; simp [y, hx]
    exact ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

lemma residue_ne_zero_iff (x : stalk P) : IsLocalRing.residue (stalk P) x ≠ 0 ↔ ‖(x : P)‖ = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_integers_iff]

lemma infinite_residueField {S : Set P} (hS : S.Infinite) (h1 : ∀ s ∈ S, ‖s‖ = 1)
    (h2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ‖s - s'‖ = 1) :
    Infinite (IsLocalRing.ResidueField (stalk P)) := by
  have : Infinite S := hS.to_subtype
  let F : S → IsLocalRing.ResidueField (stalk P) := fun s =>
    IsLocalRing.residue (stalk P) ⟨s.1, mem_integers.2 (h1 s.1 s.2).le⟩
  refine Infinite.of_injective F fun s s' hss => ?_
  by_contra hne
  have hne' : s.1 ≠ s'.1 := fun h => hne (Subtype.ext h)
  have := (residue_ne_zero_iff (⟨s.1 - s'.1, mem_integers.2 (h2 _ s.2 _ s'.2 hne').le⟩ : stalk P)).2
    (h2 _ s.2 _ s'.2 hne')
  apply this
  have e : (⟨s.1 - s'.1, mem_integers.2 (h2 _ s.2 _ s'.2 hne').le⟩ : stalk P) =
      ⟨s.1, mem_integers.2 (h1 s.1 s.2).le⟩ - ⟨s'.1, mem_integers.2 (h1 s'.1 s'.2).le⟩ := rfl
  rw [e, map_sub]; exact sub_eq_zero.2 hss

lemma infinite_residueField_of_large {k : Type u} [Field k] [Algebra k P] (hP : LargeAction k P) :
    Infinite (IsLocalRing.ResidueField (stalk P)) := by
  obtain ⟨S, hS, h1, h2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.exists_separating_element hP
  exact infinite_residueField (S := S) (fun h => hS h.countable) h1 h2

lemma exists_norm_evalAt_eq_one {σ : Type} [Infinite (IsLocalRing.ResidueField (stalk P))]
    (Q : MvPolynomial σ P) (hQ : ∀ I, ‖Q.coeff I‖ ≤ 1) {I₀ : σ →₀ ℕ} (hI₀ : ‖Q.coeff I₀‖ = 1) :
    ∃ u : σ → P, (∀ m, ‖u m‖ ≤ 1) ∧ ‖MvPolynomial.eval u Q‖ = 1 := by
  classical
  let c : (σ →₀ ℕ) → stalk P := fun I => ⟨Q.coeff I, mem_integers.2 (hQ I)⟩
  let Q' : MvPolynomial σ (stalk P) := ∑ I ∈ Q.support, MvPolynomial.monomial I (c I)
  have hmap : MvPolynomial.map (stalk P).subtype Q' = Q := by
    simp only [Q', map_sum, MvPolynomial.map_monomial]
    conv_rhs => rw [Q.as_sum]
    rfl
  let κ := IsLocalRing.ResidueField (stalk P)
  let Qb : MvPolynomial σ κ := MvPolynomial.map (IsLocalRing.residue (stalk P)) Q'
  have hcoeff : ∀ I, Q'.coeff I = c I := fun I => by
    simp only [Q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => by
      rw [if_pos rfl]; exact Subtype.ext (MvPolynomial.notMem_support_iff.1 h))]
    rw [if_pos rfl]
  have hQb : Qb ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff I₀) h0
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_zero_apply] at this
    exact (residue_ne_zero_iff (c I₀)).2 hI₀ this
  obtain ⟨ub, hub⟩ : ∃ ub : σ → κ, MvPolynomial.eval ub Qb ≠ 0 := by
    by_contra h
    push Not at h
    exact hQb (MvPolynomial.funext fun x => by rw [h x, map_zero])
  choose u' hu' using fun m => IsLocalRing.residue_surjective (ub m)
  refine ⟨fun m => (u' m : P), fun m => mem_integers.1 (u' m).2, ?_⟩
  have e1 : MvPolynomial.eval ub Qb = IsLocalRing.residue (stalk P) (MvPolynomial.eval u' Q') := by
    rw [MvPolynomial.eval_map, ← funext hu', MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left]
    rfl
  have e2 : MvPolynomial.eval (fun m => (u' m : P)) Q = ((MvPolynomial.eval u' Q' : stalk P) : P) := by
    rw [← hmap, MvPolynomial.eval_map]
    change _ = (stalk P).subtype (MvPolynomial.eval₂ (RingHom.id _) u' Q')
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [e2, ← residue_ne_zero_iff, ← e1]; exact hub

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
