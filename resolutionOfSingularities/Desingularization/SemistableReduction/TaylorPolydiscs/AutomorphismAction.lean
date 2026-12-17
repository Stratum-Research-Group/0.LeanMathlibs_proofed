import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev normValuationSubring (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_normValuationSubring_iff {x : E} : x ∈ normValuationSubring E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_iff_norm_eq_one (a : normValuationSubring E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 (w : normValuationSubring E).2
    have h2 : ‖(((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 ((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E).2
    have h3 : ((w : normValuationSubring E) : E) * (((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E) = 1 := by
      calc _ = (((w : normValuationSubring E) * ((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : normValuationSubring E) : E) := rfl
        _ = ((1 : normValuationSubring E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : normValuationSubring E) : E), norm_nonneg (((w⁻¹ : (normValuationSubring E)ˣ) : normValuationSubring E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ normValuationSubring E := mem_normValuationSubring_iff.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma residue_eq_zero_iff_norm_lt_one (a : normValuationSubring E) : IsLocalRing.residue (normValuationSubring E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_norm_eq_one]
  have := mem_normValuationSubring_iff.1 a.2
  exact ⟨fun h => lt_of_le_of_ne this h, fun h => ne_of_lt h⟩

lemma residue_ne_zero_iff_norm_eq_one (a : normValuationSubring E) : IsLocalRing.residue (normValuationSubring E) a ≠ 0 ↔ ‖(a : E)‖ = 1 := by
  rw [Ne, residue_eq_zero_iff_norm_lt_one]
  have := mem_normValuationSubring_iff.1 a.2
  constructor
  · intro h; exact le_antisymm this (not_lt.1 h)
  · intro h; rw [h]; exact lt_irrefl 1

lemma residue_eq_residue_iff_norm_sub_lt_one (a b : normValuationSubring E) :
    IsLocalRing.residue (normValuationSubring E) a = IsLocalRing.residue (normValuationSubring E) b ↔ ‖(a : E) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]; rfl

lemma charP_residueField (p : ℕ) [hp : Fact p.Prime] [CharP E p] : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField E) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : normValuationSubring E)) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue (normValuationSubring E)), this, map_zero]

lemma norm_le_one_of_monic_root {q : Polynomial (normValuationSubring E)} (hq : q.Monic) {x : E}
    (hx : (q.map (normValuationSubring E).subtype).eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  set n := q.natDegree
  have hq1 : (q.map (normValuationSubring E).subtype).Monic := hq.map _
  have hn : (q.map (normValuationSubring E).subtype).natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective (normValuationSubring E).subtype_injective _
  rw [Polynomial.eval_eq_sum_range, hn] at hx
  rw [Finset.sum_range_succ] at hx
  have hlead : (q.map (normValuationSubring E).subtype).coeff n = 1 := by
    rw [← hn]; exact hq1
  rw [hlead, one_mul] at hx
  have hbig : ∀ i ∈ Finset.range n, ‖(q.map (normValuationSubring E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    intro i hi
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖((q.coeff i : normValuationSubring E) : E)‖ ≤ 1 := mem_normValuationSubring_iff.1 (q.coeff i).2
    calc ‖((q.coeff i : normValuationSubring E) : E)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ i := one_mul _
      _ < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (lt_trans one_pos hlt) _
  have hsum : ‖∑ i ∈ Finset.range n, (q.map (normValuationSubring E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Finset.eq_empty_or_nonempty (Finset.range n) with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact hpos
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _
        (fun i => ‖(q.map (normValuationSubring E).subtype).coeff i * x ^ i‖) hne
      exact lt_of_le_of_lt
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax) (hbig j hj)
  have : x ^ n = -∑ i ∈ Finset.range n, (q.map (normValuationSubring E).subtype).coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
  have h2 := congrArg norm this
  rw [norm_neg, norm_pow] at h2
  linarith

lemma isAlgClosed_residueField [IsAlgClosed E] : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField E) := by
  refine IsAlgClosed.of_exists_root _ (fun q hq hirr => ?_)
  have hl : q ∈ Polynomial.lifts (IsLocalRing.residue (normValuationSubring E)) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hdeg1 : (q0.map (normValuationSubring E).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (normValuationSubring E).subtype_injective, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg1
  have hx1 := norm_le_one_of_monic_root hmon hx
  refine ⟨IsLocalRing.residue (normValuationSubring E) ⟨x, mem_normValuationSubring_iff.2 hx1⟩, ?_⟩
  have h0 : q0.eval (⟨x, mem_normValuationSubring_iff.2 hx1⟩ : normValuationSubring E) = 0 := by
    apply (normValuationSubring E).subtype_injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}
  (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

lemma apply_mem_tensorSpan (h : L) : Ψ h ∈ tensorSpan Ψ := Submodule.subset_span ⟨h, rfl⟩

lemma C_mem_tensorSpan (c : P) : (C c : MvPowerSeries (Fin m) P) ∈ tensorSpan Ψ := by
  have : (C c : MvPowerSeries (Fin m) P) = c • Ψ 1 := by
    rw [map_one, smul_eq_C_mul, mul_one]
  rw [this]; exact Submodule.smul_mem _ _ (apply_mem_tensorSpan Ψ 1)

lemma mul_mem_tensorSpan {x y : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hy : y ∈ tensorSpan Ψ) :
    x * y ∈ tensorSpan Ψ := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨a, rfl⟩ := hx0
    induction hy using Submodule.span_induction with
    | mem y hy0 => obtain ⟨b, rfl⟩ := hy0; rw [← map_mul]; exact apply_mem_tensorSpan Ψ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1

def spanSubalgebra : Subalgebra P (MvPowerSeries (Fin m) P) where
  carrier := tensorSpan Ψ
  mul_mem' := mul_mem_tensorSpan Ψ
  add_mem' := Submodule.add_mem _
  algebraMap_mem' c := by
    show algebraMap P (MvPowerSeries (Fin m) P) c ∈ tensorSpan Ψ
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact C_mem_tensorSpan Ψ c

lemma aeval_mem_tensorSpan {ι : Type} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, z i ∈ tensorSpan Ψ)
    (G : MvPolynomial ι P) : MvPolynomial.aeval z G ∈ tensorSpan Ψ := by
  have h1 : MvPolynomial.aeval z G ∈ Algebra.adjoin P (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
  have h2 : Algebra.adjoin P (Set.range z) ≤ spanSubalgebra Ψ := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hz i
  exact h2 h1

lemma isBdd_of_mem_tensorSpan [IsUltrametricDist P] (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {x : MvPowerSeries (Fin m) P}
    (hx : x ∈ tensorSpan Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
  induction hx using Submodule.span_induction with
  | mem x hx0 => obtain ⟨a, rfl⟩ := hx0; exact hb a
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x z _ _ h1 h2 => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add h1 h2
  | smul c x _ h1 => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c h1

abbrev FiniteRepresentation (L P : Type u) := Σ r : ℕ, (Fin r → P) × (Fin r → L)

noncomputable def FiniteRepresentation.value (ρ : FiniteRepresentation L P) : MvPowerSeries (Fin m) P := ∑ s, ρ.2.1 s • Ψ (ρ.2.2 s)

noncomputable def FiniteRepresentation.twistedValue (g : P ≃ₐ[k] P) (ρ : FiniteRepresentation L P) : MvPowerSeries (Fin m) P :=
  ∑ s, g (ρ.2.1 s) • Ψ (ρ.2.2 s)

lemma sum_smul_mem_tensorSpan {ι : Type} [Fintype ι] (c : ι → P) (h : ι → L) :
    ∑ i, c i • Ψ (h i) ∈ tensorSpan Ψ :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (apply_mem_tensorSpan Ψ _)

lemma exists_finiteRepresentation_value_eq {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) : ∃ ρ : FiniteRepresentation L P, ρ.value Ψ = x := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨a, rfl⟩ := hx0
    exact ⟨⟨1, fun _ => 1, fun _ => a⟩, by simp [FiniteRepresentation.value]⟩
  | zero => exact ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp [FiniteRepresentation.value]⟩
  | add x z _ _ h1 h2 =>
    obtain ⟨⟨r, c, h⟩, rfl⟩ := h1
    obtain ⟨⟨r', c', h'⟩, rfl⟩ := h2
    refine ⟨⟨r + r', Fin.append c c', Fin.append h h'⟩, ?_⟩
    simp [FiniteRepresentation.value, Fin.sum_univ_add]
  | smul a x _ h1 =>
    obtain ⟨⟨r, c, h⟩, rfl⟩ := h1
    refine ⟨⟨r, fun s => a * c s, h⟩, ?_⟩
    simp [FiniteRepresentation.value, Finset.smul_sum, smul_smul]

def PreservesSupNorm (g : P ≃ₐ[k] P) : Prop := ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s))

variable [IsUltrametricDist P] {Ψ}

lemma twistedValue_eq_of_value_eq (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) {ρ ρ' : FiniteRepresentation L P}
    (he : ρ.value Ψ = ρ'.value Ψ) : ρ.twistedValue Ψ g = ρ'.twistedValue Ψ g := by
  obtain ⟨r, c, h⟩ := ρ
  obtain ⟨r', c', h'⟩ := ρ'
  have h1 := hg (r + r') (Fin.append c (-c')) (Fin.append h h')
  have e1 : ∑ s, Fin.append c (-c') s • Ψ (Fin.append h h' s) =
      FiniteRepresentation.value Ψ ⟨r, c, h⟩ - FiniteRepresentation.value Ψ ⟨r', c', h'⟩ := by
    simp [FiniteRepresentation.value, Fin.sum_univ_add, sub_eq_add_neg, neg_smul]
  have e2 : ∑ s, g (Fin.append c (-c') s) • Ψ (Fin.append h h' s) =
      FiniteRepresentation.twistedValue Ψ g ⟨r, c, h⟩ - FiniteRepresentation.twistedValue Ψ g ⟨r', c', h'⟩ := by
    simp [FiniteRepresentation.twistedValue, Fin.sum_univ_add, sub_eq_add_neg, neg_smul, map_neg]
  rw [e1, e2, he, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at h1
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (FiniteRepresentation.twistedValue Ψ g ⟨r, c, h⟩ - FiniteRepresentation.twistedValue Ψ g ⟨r', c', h'⟩) := by
    rw [← e2]; exact isBdd_of_mem_tensorSpan Ψ hb (sum_smul_mem_tensorSpan Ψ _ _)
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hbd h1)

open Classical in
noncomputable def automorphismAction (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (g : P ≃ₐ[k] P)
    (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) P :=
  if hx : ∃ ρ : FiniteRepresentation L P, ρ.value Ψ = x then (Classical.choose hx).twistedValue Ψ g else 0

lemma automorphismAction_value_eq_twistedValue (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (ρ : FiniteRepresentation L P) :
    automorphismAction Ψ g (ρ.value Ψ) = ρ.twistedValue Ψ g := by
  have hx : ∃ ρ' : FiniteRepresentation L P, ρ'.value Ψ = ρ.value Ψ := ⟨ρ, rfl⟩
  rw [automorphismAction, dif_pos hx]
  exact twistedValue_eq_of_value_eq hb hg (Classical.choose_spec hx)

lemma automorphismAction_sum_smul (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) {ι : Type}
    [Fintype ι] (c : ι → P) (h : ι → L) :
    automorphismAction Ψ g (∑ i, c i • Ψ (h i)) = ∑ i, g (c i) • Ψ (h i) := by
  have e := Fintype.equivFin ι
  have h1 := automorphismAction_value_eq_twistedValue hb hg ⟨Fintype.card ι, c ∘ e.symm, h ∘ e.symm⟩
  simp only [FiniteRepresentation.value, FiniteRepresentation.twistedValue, Function.comp] at h1
  rwa [Equiv.sum_comp e.symm (fun i => g (c i) • Ψ (h i)),
    Equiv.sum_comp e.symm (fun i => c i • Ψ (h i))] at h1

lemma automorphismAction_mem_tensorSpan {g : P ≃ₐ[k] P} (x : MvPowerSeries (Fin m) P) : automorphismAction Ψ g x ∈ tensorSpan Ψ := by
  unfold automorphismAction; split_ifs
  · exact sum_smul_mem_tensorSpan Ψ _ _
  · exact Submodule.zero_mem _

lemma supNorm_automorphismAction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) : Desingularization.NonarchimedeanAnalysis.supNorm (automorphismAction Ψ g x) = Desingularization.NonarchimedeanAnalysis.supNorm x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hx
  rw [automorphismAction_value_eq_twistedValue hb hg]; exact hg r c h

lemma automorphismAction_add (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hy : y ∈ tensorSpan Ψ) :
    automorphismAction Ψ g (x + y) = automorphismAction Ψ g x + automorphismAction Ψ g y := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hx
  obtain ⟨⟨r', c', h'⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hy
  have e : FiniteRepresentation.value Ψ ⟨r, c, h⟩ + FiniteRepresentation.value Ψ ⟨r', c', h'⟩ =
      ∑ i : Fin r ⊕ Fin r', Sum.elim c c' i • Ψ (Sum.elim h h' i) := by
    simp [FiniteRepresentation.value, Fintype.sum_sum_type]
  rw [e, automorphismAction_sum_smul hb hg, automorphismAction_value_eq_twistedValue hb hg, automorphismAction_value_eq_twistedValue hb hg]
  simp [FiniteRepresentation.twistedValue, Fintype.sum_sum_type]

lemma automorphismAction_smul (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (a : P)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) : automorphismAction Ψ g (a • x) = g a • automorphismAction Ψ g x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hx
  have e : a • FiniteRepresentation.value Ψ ⟨r, c, h⟩ = ∑ i : Fin r, (a * c i) • Ψ (h i) := by
    simp [FiniteRepresentation.value, Finset.smul_sum, smul_smul]
  rw [e, automorphismAction_sum_smul hb hg, automorphismAction_value_eq_twistedValue hb hg]
  simp [FiniteRepresentation.twistedValue, Finset.smul_sum, smul_smul]

lemma automorphismAction_mul (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hy : y ∈ tensorSpan Ψ) :
    automorphismAction Ψ g (x * y) = automorphismAction Ψ g x * automorphismAction Ψ g y := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hx
  obtain ⟨⟨r', c', h'⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hy
  have e : FiniteRepresentation.value Ψ ⟨r, c, h⟩ * FiniteRepresentation.value Ψ ⟨r', c', h'⟩ =
      ∑ i : Fin r × Fin r', (c i.1 * c' i.2) • Ψ (h i.1 * h' i.2) := by
    simp only [FiniteRepresentation.value, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul, smul_mul_smul_comm]
  rw [e, automorphismAction_sum_smul hb hg, automorphismAction_value_eq_twistedValue hb hg, automorphismAction_value_eq_twistedValue hb hg]
  simp only [FiniteRepresentation.twistedValue, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul, smul_mul_smul_comm]

lemma automorphismAction_sub (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) (hy : y ∈ tensorSpan Ψ) :
    automorphismAction Ψ g (x - y) = automorphismAction Ψ g x - automorphismAction Ψ g y := by
  have hy' : (-1 : P) • y ∈ tensorSpan Ψ := Submodule.smul_mem _ _ hy
  rw [sub_eq_add_neg, ← neg_one_smul P y, automorphismAction_add hb hg hx hy', automorphismAction_smul hb hg _ hy, map_neg,
    map_one, neg_one_smul, ← sub_eq_add_neg]

lemma automorphismAction_image_eq_self (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (a : L) :
    automorphismAction Ψ g (Ψ a) = Ψ a := by
  have e : Ψ a = ∑ _i : Unit, (1 : P) • Ψ a := by simp
  rw [e, automorphismAction_sum_smul hb hg (fun _ => (1 : P)) (fun _ => a)]; simp

lemma automorphismAction_C (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (a : P) :
    automorphismAction Ψ g (C a) = C (g a) := by
  have e : ∀ b : P, (C b : MvPowerSeries (Fin m) P) = ∑ _i : Unit, b • Ψ 1 := by
    intro b; simp [smul_eq_C_mul]
  rw [e, automorphismAction_sum_smul hb hg (fun _ => a) (fun _ => (1 : L)), e]

lemma preservesSupNorm_mul {g₁ g₂ : P ≃ₐ[k] P} (h₁ : PreservesSupNorm Ψ g₁) (h₂ : PreservesSupNorm Ψ g₂) : PreservesSupNorm Ψ (g₁ * g₂) := by
  intro r c h
  rw [← h₂ r c h, ← h₁ r (fun s => g₂ (c s)) h]; rfl

lemma preservesSupNorm_one : PreservesSupNorm Ψ (1 : P ≃ₐ[k] P) := fun r c h => rfl

lemma preservesSupNorm_inv {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) : PreservesSupNorm Ψ g⁻¹ := by
  intro r c h
  have := hg r (fun s => g⁻¹ (c s)) h
  simp only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this ⊢
  exact this.symm

lemma automorphismAction_automorphismAction (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g₁ g₂ : P ≃ₐ[k] P} (h₁ : PreservesSupNorm Ψ g₁) (h₂ : PreservesSupNorm Ψ g₂)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) : automorphismAction Ψ g₁ (automorphismAction Ψ g₂ x) = automorphismAction Ψ (g₁ * g₂) x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hx
  rw [automorphismAction_value_eq_twistedValue hb h₂, automorphismAction_value_eq_twistedValue hb (preservesSupNorm_mul h₁ h₂), FiniteRepresentation.twistedValue, automorphismAction_sum_smul hb h₁]; rfl

lemma automorphismAction_one (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {x : MvPowerSeries (Fin m) P} (hx : x ∈ tensorSpan Ψ) :
    automorphismAction Ψ 1 x = x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_finiteRepresentation_value_eq Ψ hx
  rw [automorphismAction_value_eq_twistedValue hb preservesSupNorm_one]; rfl

lemma constantCoeff_sum_smul {η : L →ₐ[k] P} (hc : ∀ h, constantCoeff (Ψ h) = η h) {ι : Type} [Fintype ι]
    (c : ι → P) (h : ι → L) : constantCoeff (∑ i, c i • Ψ (h i)) = ∑ i, c i * η (h i) := by
  simp [map_sum, hc]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
