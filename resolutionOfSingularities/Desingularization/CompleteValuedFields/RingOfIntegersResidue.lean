import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CompleteValuedFields.FormalPartialDerivComp
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev ringOfIntegers (P : Type u) [NormedField P] [IsUltrametricDist P] : ValuationSubring P :=
  (NormedField.valuation (K := P)).valuationSubring

lemma mem_ringOfIntegers {x : P} : x ∈ ringOfIntegers P ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

lemma isUnit_ringOfIntegers_iff (x : ringOfIntegers P) : IsUnit x ↔ ‖(x : P)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : ringOfIntegers P) : P)‖ ≤ 1 := mem_ringOfIntegers.1 (w : ringOfIntegers P).2
    have h2 : ‖((w⁻¹ : (ringOfIntegers P)ˣ) : ringOfIntegers P).1‖ ≤ 1 := mem_ringOfIntegers.1 ((w⁻¹ : (ringOfIntegers P)ˣ) : ringOfIntegers P).2
    have h3 : ((w : ringOfIntegers P) : P) * ((w⁻¹ : (ringOfIntegers P)ˣ) : ringOfIntegers P) = 1 := by
      exact congrArg Subtype.val (Units.mul_inv w)
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : ringOfIntegers P) : P), norm_nonneg (((w⁻¹ : (ringOfIntegers P)ˣ) : ringOfIntegers P) : P)]
  · intro h
    have hx : (x : P) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    let y : ringOfIntegers P := ⟨(x : P)⁻¹, mem_ringOfIntegers.2 (by rw [norm_inv, h, inv_one])⟩
    have hxy : x * y = 1 := by ext; simp [y, hx]
    exact ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

lemma residue_ne_zero_iff_norm_eq_one (x : ringOfIntegers P) : IsLocalRing.residue (ringOfIntegers P) x ≠ 0 ↔ ‖(x : P)‖ = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_ringOfIntegers_iff]

lemma infinite_residueField_of_norm_sub_eq_one {S : Set P} (hS : S.Infinite) (h1 : ∀ s ∈ S, ‖s‖ = 1)
    (h2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ‖s - s'‖ = 1) :
    Infinite (IsLocalRing.ResidueField (ringOfIntegers P)) := by
  have : Infinite S := hS.to_subtype
  let F : S → IsLocalRing.ResidueField (ringOfIntegers P) := fun s =>
    IsLocalRing.residue (ringOfIntegers P) ⟨s.1, mem_ringOfIntegers.2 (h1 s.1 s.2).le⟩
  refine Infinite.of_injective F fun s s' hss => ?_
  by_contra hne
  have hne' : s.1 ≠ s'.1 := fun h => hne (Subtype.ext h)
  have := (residue_ne_zero_iff_norm_eq_one (⟨s.1 - s'.1, mem_ringOfIntegers.2 (h2 _ s.2 _ s'.2 hne').le⟩ : ringOfIntegers P)).2
    (h2 _ s.2 _ s'.2 hne')
  apply this
  have e : (⟨s.1 - s'.1, mem_ringOfIntegers.2 (h2 _ s.2 _ s'.2 hne').le⟩ : ringOfIntegers P) =
      ⟨s.1, mem_ringOfIntegers.2 (h1 s.1 s.2).le⟩ - ⟨s'.1, mem_ringOfIntegers.2 (h1 s'.1 s'.2).le⟩ := rfl
  rw [e, map_sub]
  exact sub_eq_zero.2 hss

lemma infinite_residueField_of_isLargeValuedField {k : Type u} [Field k] [Algebra k P] (hP : IsLargeValuedField k P) :
    Infinite (IsLocalRing.ResidueField (ringOfIntegers P)) := by
  obtain ⟨S, hS, hG⟩ := hP.unc
  refine infinite_residueField_of_norm_sub_eq_one (S := S) (fun h => hS h.countable) (fun s hs => ?_)
    fun s hs s' hs' hne => ?_
  · have := hG (MvPolynomial.X ⟨s, hs⟩) (MvPolynomial.X_ne_zero _)
    simpa using this
  · have hne' : (⟨s, hs⟩ : S) ≠ ⟨s', hs'⟩ := fun h => hne (congrArg Subtype.val h)
    have := hG (MvPolynomial.X ⟨s, hs⟩ - MvPolynomial.X ⟨s', hs'⟩) (by
      rw [sub_ne_zero]; exact fun h => hne' (MvPolynomial.X_injective h))
    simpa using this

lemma exists_norm_eval_eq_one {σ : Type} [Infinite (IsLocalRing.ResidueField (ringOfIntegers P))]
    (Q : MvPolynomial σ P) (hQ : ∀ I, ‖Q.coeff I‖ ≤ 1) {I₀ : σ →₀ ℕ} (hI₀ : ‖Q.coeff I₀‖ = 1) :
    ∃ u : σ → P, (∀ m, ‖u m‖ ≤ 1) ∧ ‖MvPolynomial.eval u Q‖ = 1 := by
  classical
  let c : (σ →₀ ℕ) → ringOfIntegers P := fun I => ⟨Q.coeff I, mem_ringOfIntegers.2 (hQ I)⟩
  let Q' : MvPolynomial σ (ringOfIntegers P) := ∑ I ∈ Q.support, MvPolynomial.monomial I (c I)
  have hmap : MvPolynomial.map (ringOfIntegers P).subtype Q' = Q := by
    simp only [Q', map_sum, MvPolynomial.map_monomial]
    conv_rhs => rw [Q.as_sum]
    rfl
  let κ := IsLocalRing.ResidueField (ringOfIntegers P)
  let Qb : MvPolynomial σ κ := MvPolynomial.map (IsLocalRing.residue (ringOfIntegers P)) Q'
  have hcoeff : ∀ I, Q'.coeff I = c I := fun I => by
    simp only [Q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => by
      rw [if_pos rfl]; exact Subtype.ext (MvPolynomial.notMem_support_iff.1 h))]
    rw [if_pos rfl]
  have hQb : Qb ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff I₀) h0
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_zero_apply] at this
    exact (residue_ne_zero_iff_norm_eq_one (c I₀)).2 hI₀ this
  obtain ⟨ub, hub⟩ : ∃ ub : σ → κ, MvPolynomial.eval ub Qb ≠ 0 := by
    by_contra h
    push Not at h
    exact hQb (MvPolynomial.funext fun x => by rw [h x, map_zero])
  choose u' hu' using fun m => IsLocalRing.residue_surjective (ub m)
  refine ⟨fun m => (u' m : P), fun m => mem_ringOfIntegers.1 (u' m).2, ?_⟩
  have e1 : MvPolynomial.eval ub Qb = IsLocalRing.residue (ringOfIntegers P) (MvPolynomial.eval u' Q') := by
    rw [MvPolynomial.eval_map, ← funext hu', MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left]
    rfl
  have e2 : MvPolynomial.eval (fun m => (u' m : P)) Q =
      ((MvPolynomial.eval u' Q' : ringOfIntegers P) : P) := by
    rw [← hmap, MvPolynomial.eval_map]
    change _ = (ringOfIntegers P).subtype (MvPolynomial.eval₂ (RingHom.id _) u' Q')
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [e2, ← residue_ne_zero_iff_norm_eq_one, ← e1]
  exact hub

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
