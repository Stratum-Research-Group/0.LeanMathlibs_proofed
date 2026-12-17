import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Hull
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable abbrev divisorRing (E : Type u) [NormedField E] [IsUltrametricDist E] : ValuationSubring E :=
  (NormedField.valuation (K := E)).valuationSubring

lemma mem_valuationRing {x : E} : x ∈ divisorRing E ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_valuationRing_iff (a : divisorRing E) : IsUnit a ↔ ‖(a : E)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ‖((w : divisorRing E) : E)‖ ≤ 1 := mem_valuationRing.1 (w : divisorRing E).2
    have h2 : ‖(((w⁻¹ : (divisorRing E)ˣ) : divisorRing E) : E)‖ ≤ 1 := mem_valuationRing.1 ((w⁻¹ : (divisorRing E)ˣ) : divisorRing E).2
    have h3 : ((w : divisorRing E) : E) * (((w⁻¹ : (divisorRing E)ˣ) : divisorRing E) : E) = 1 := by
      calc _ = (((w : divisorRing E) * ((w⁻¹ : (divisorRing E)ˣ) : divisorRing E) : divisorRing E) : E) := rfl
        _ = ((1 : divisorRing E) : E) := by rw [Units.mul_inv]
        _ = 1 := rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg ((w : divisorRing E) : E), norm_nonneg (((w⁻¹ : (divisorRing E)ˣ) : divisorRing E) : E)]
  · intro h
    have ha : (a : E) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hb : (a : E)⁻¹ ∈ divisorRing E := mem_valuationRing.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hb⟩, Subtype.ext (by simp [ha])⟩

lemma residue_eq_zero_iff (a : divisorRing E) : IsLocalRing.residue (divisorRing E) a = 0 ↔ ‖(a : E)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_valuationRing_iff]
  have := mem_valuationRing.1 a.2
  exact ⟨fun h => lt_of_le_of_ne this h, fun h => ne_of_lt h⟩

lemma residue_ne_zero_iff (a : divisorRing E) : IsLocalRing.residue (divisorRing E) a ≠ 0 ↔ ‖(a : E)‖ = 1 := by
  rw [Ne, residue_eq_zero_iff]
  have := mem_valuationRing.1 a.2
  constructor
  · intro h; exact le_antisymm this (not_lt.1 h)
  · intro h; rw [h]; exact lt_irrefl 1

lemma residue_eq_iff (a b : divisorRing E) :
    IsLocalRing.residue (divisorRing E) a = IsLocalRing.residue (divisorRing E) b ↔ ‖(a : E) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; rfl

lemma charP_residueField (p : ℕ) [hp : Fact p.Prime] [CharP E p] : CharP (residue E) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : divisorRing E)) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue (divisorRing E)), this, map_zero]

lemma norm_le_one_of_monic_root {q : Polynomial (divisorRing E)} (hq : q.Monic) {x : E}
    (hx : (q.map (divisorRing E).subtype).eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  set n := q.natDegree
  have hq1 : (q.map (divisorRing E).subtype).Monic := hq.map _
  have hn : (q.map (divisorRing E).subtype).natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective (divisorRing E).subtype_injective _
  rw [Polynomial.eval_eq_sum_range, hn] at hx
  rw [Finset.sum_range_succ] at hx
  have hlead : (q.map (divisorRing E).subtype).coeff n = 1 := by
    rw [← hn]; exact hq1
  rw [hlead, one_mul] at hx
  have hbig : ∀ i ∈ Finset.range n, ‖(q.map (divisorRing E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    intro i hi
    rw [norm_mul, norm_pow, Polynomial.coeff_map]
    have hc : ‖((q.coeff i : divisorRing E) : E)‖ ≤ 1 := mem_valuationRing.1 (q.coeff i).2
    calc ‖((q.coeff i : divisorRing E) : E)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)
      _ = ‖x‖ ^ i := one_mul _
      _ < ‖x‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have hpos : 0 < ‖x‖ ^ n := pow_pos (lt_trans one_pos hlt) _
  have hsum : ‖∑ i ∈ Finset.range n, (q.map (divisorRing E).subtype).coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Finset.eq_empty_or_nonempty (Finset.range n) with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact hpos
    · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _
        (fun i => ‖(q.map (divisorRing E).subtype).coeff i * x ^ i‖) hne
      exact lt_of_le_of_lt
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax) (hbig j hj)
  have : x ^ n = -∑ i ∈ Finset.range n, (q.map (divisorRing E).subtype).coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
  have h2 := congrArg norm this
  rw [norm_neg, norm_pow] at h2
  linarith

lemma isAlgClosed_residueField [IsAlgClosed E] : IsAlgClosed (residue E) := by
  refine IsAlgClosed.of_exists_root _ (fun q hq hirr => ?_)
  have hl : q ∈ Polynomial.lifts (IsLocalRing.residue (divisorRing E)) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hdeg1 : (q0.map (divisorRing E).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (divisorRing E).subtype_injective, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg1
  have hx1 := norm_le_one_of_monic_root hmon hx
  refine ⟨IsLocalRing.residue (divisorRing E) ⟨x, mem_valuationRing.2 hx1⟩, ?_⟩
  have h0 : q0.eval (⟨x, mem_valuationRing.2 hx1⟩ : divisorRing E) = 0 := by
    apply (divisorRing E).subtype_injective
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {m : ℕ}
  (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

lemma psi_mem (h : L) : Ψ h ∈ specialization Ψ := Submodule.subset_span ⟨h, rfl⟩

lemma C_mem_span (c : P) : (C c : MvPowerSeries (Fin m) P) ∈ specialization Ψ := by
  have : (C c : MvPowerSeries (Fin m) P) = c • Ψ 1 := by
    rw [map_one, smul_eq_C_mul, mul_one]
  rw [this]; exact Submodule.smul_mem _ _ (psi_mem Ψ 1)

lemma mul_mem_span {x y : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hy : y ∈ specialization Ψ) :
    x * y ∈ specialization Ψ := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨a, rfl⟩ := hx0
    induction hy using Submodule.span_induction with
    | mem y hy0 => obtain ⟨b, rfl⟩ := hy0; rw [← map_mul]; exact psi_mem Ψ _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1

def SpecAlgebra : Subalgebra P (MvPowerSeries (Fin m) P) where
  carrier := specialization Ψ
  mul_mem' := mul_mem_span Ψ
  add_mem' := Submodule.add_mem _
  algebraMap_mem' c := by
    show algebraMap P (MvPowerSeries (Fin m) P) c ∈ specialization Ψ
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact C_mem_span Ψ c

lemma aeval_mem_span {ι : Type} {z : ι → MvPowerSeries (Fin m) P} (hz : ∀ i, z i ∈ specialization Ψ)
    (G : MvPolynomial ι P) : MvPolynomial.aeval z G ∈ specialization Ψ := by
  have h1 : MvPolynomial.aeval z G ∈ Algebra.adjoin P (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
  have h2 : Algebra.adjoin P (Set.range z) ≤ SpecAlgebra Ψ := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hz i
  exact h2 h1

lemma isBounded_of_mem [IsUltrametricDist P] (hb : ∀ h, IsBounded (Ψ h)) {x : MvPowerSeries (Fin m) P}
    (hx : x ∈ specialization Ψ) : IsBounded x := by
  induction hx using Submodule.span_induction with
  | mem x hx0 => obtain ⟨a, rfl⟩ := hx0; exact hb a
  | zero => exact hasBoundedCoeffs_zero
  | add x z _ _ h1 h2 => exact hasBoundedCoeffs_add h1 h2
  | smul c x _ h1 => exact hasBoundedCoeffs_smul c h1

abbrev Representative (L P : Type u) := Σ r : ℕ, (Fin r → P) × (Fin r → L)

noncomputable def Representative.val (ρ : Representative L P) : MvPowerSeries (Fin m) P := ∑ s, ρ.2.1 s • Ψ (ρ.2.2 s)

noncomputable def Representative.twist (g : P ≃ₐ[k] P) (ρ : Representative L P) : MvPowerSeries (Fin m) P :=
  ∑ s, g (ρ.2.1 s) • Ψ (ρ.2.2 s)

lemma sum_mem_span {ι : Type} [Fintype ι] (c : ι → P) (h : ι → L) :
    ∑ i, c i • Ψ (h i) ∈ specialization Ψ :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (psi_mem Ψ _)

lemma exists_representative {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) : ∃ ρ : Representative L P, ρ.val Ψ = x := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨a, rfl⟩ := hx0
    exact ⟨⟨1, fun _ => 1, fun _ => a⟩, by simp [Representative.val]⟩
  | zero => exact ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp [Representative.val]⟩
  | add x z _ _ h1 h2 =>
    obtain ⟨⟨r, c, h⟩, rfl⟩ := h1
    obtain ⟨⟨r', c', h'⟩, rfl⟩ := h2
    refine ⟨⟨r + r', Fin.append c c', Fin.append h h'⟩, ?_⟩
    simp [Representative.val, Fin.sum_univ_add]
  | smul a x _ h1 =>
    obtain ⟨⟨r, c, h⟩, rfl⟩ := h1
    refine ⟨⟨r, fun s => a * c s, h⟩, ?_⟩
    simp [Representative.val, Finset.smul_sum, smul_smul]

def SeriesPresentation (g : P ≃ₐ[k] P) : Prop := ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
    supNorm (∑ s, g (c s) • Ψ (h s)) = supNorm (∑ s, c s • Ψ (h s))

variable [IsUltrametricDist P] {Ψ}

lemma twist_eq (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) {ρ ρ' : Representative L P}
    (he : ρ.val Ψ = ρ'.val Ψ) : ρ.twist Ψ g = ρ'.twist Ψ g := by
  obtain ⟨r, c, h⟩ := ρ
  obtain ⟨r', c', h'⟩ := ρ'
  have h1 := hg (r + r') (Fin.append c (-c')) (Fin.append h h')
  have e1 : ∑ s, Fin.append c (-c') s • Ψ (Fin.append h h' s) =
      Representative.val Ψ ⟨r, c, h⟩ - Representative.val Ψ ⟨r', c', h'⟩ := by
    simp [Representative.val, Fin.sum_univ_add, sub_eq_add_neg, neg_smul]
  have e2 : ∑ s, g (Fin.append c (-c') s) • Ψ (Fin.append h h' s) =
      Representative.twist Ψ g ⟨r, c, h⟩ - Representative.twist Ψ g ⟨r', c', h'⟩ := by
    simp [Representative.twist, Fin.sum_univ_add, sub_eq_add_neg, neg_smul, map_neg]
  rw [e1, e2, he, sub_self, supNorm_zero] at h1
  have hbd : IsBounded (Representative.twist Ψ g ⟨r, c, h⟩ - Representative.twist Ψ g ⟨r', c', h'⟩) := by
    rw [← e2]; exact isBounded_of_mem Ψ hb (sum_mem_span Ψ _ _)
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero hbd h1)

open Classical in
noncomputable def action (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (g : P ≃ₐ[k] P)
    (x : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) P :=
  if hx : ∃ ρ : Representative L P, ρ.val Ψ = x then (Classical.choose hx).twist Ψ g else 0

lemma act_representative (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) (ρ : Representative L P) :
    action Ψ g (ρ.val Ψ) = ρ.twist Ψ g := by
  have hx : ∃ ρ' : Representative L P, ρ'.val Ψ = ρ.val Ψ := ⟨ρ, rfl⟩
  rw [action, dif_pos hx]
  exact twist_eq hb hg (Classical.choose_spec hx)

lemma act_finite (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) {ι : Type}
    [Fintype ι] (c : ι → P) (h : ι → L) :
    action Ψ g (∑ i, c i • Ψ (h i)) = ∑ i, g (c i) • Ψ (h i) := by
  have e := Fintype.equivFin ι
  have h1 := act_representative hb hg ⟨Fintype.card ι, c ∘ e.symm, h ∘ e.symm⟩
  simp only [Representative.val, Representative.twist, Function.comp] at h1
  rwa [Equiv.sum_comp e.symm (fun i => g (c i) • Ψ (h i)),
    Equiv.sum_comp e.symm (fun i => c i • Ψ (h i))] at h1

lemma act_mem {g : P ≃ₐ[k] P} (x : MvPowerSeries (Fin m) P) : action Ψ g x ∈ specialization Ψ := by
  unfold action; split_ifs
  · exact sum_mem_span Ψ _ _
  · exact Submodule.zero_mem _

lemma supNorm_act (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) : supNorm (action Ψ g x) = supNorm x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_representative Ψ hx
  rw [act_representative hb hg]; exact hg r c h

lemma act_add (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hy : y ∈ specialization Ψ) :
    action Ψ g (x + y) = action Ψ g x + action Ψ g y := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_representative Ψ hx
  obtain ⟨⟨r', c', h'⟩, rfl⟩ := exists_representative Ψ hy
  have e : Representative.val Ψ ⟨r, c, h⟩ + Representative.val Ψ ⟨r', c', h'⟩ =
      ∑ i : Fin r ⊕ Fin r', Sum.elim c c' i • Ψ (Sum.elim h h' i) := by
    simp [Representative.val, Fintype.sum_sum_type]
  rw [e, act_finite hb hg, act_representative hb hg, act_representative hb hg]
  simp [Representative.twist, Fintype.sum_sum_type]

lemma act_smul (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) (a : P)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) : action Ψ g (a • x) = g a • action Ψ g x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_representative Ψ hx
  have e : a • Representative.val Ψ ⟨r, c, h⟩ = ∑ i : Fin r, (a * c i) • Ψ (h i) := by
    simp [Representative.val, Finset.smul_sum, smul_smul]
  rw [e, act_finite hb hg, act_representative hb hg]
  simp [Representative.twist, Finset.smul_sum, smul_smul]

lemma act_mul (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hy : y ∈ specialization Ψ) :
    action Ψ g (x * y) = action Ψ g x * action Ψ g y := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_representative Ψ hx
  obtain ⟨⟨r', c', h'⟩, rfl⟩ := exists_representative Ψ hy
  have e : Representative.val Ψ ⟨r, c, h⟩ * Representative.val Ψ ⟨r', c', h'⟩ =
      ∑ i : Fin r × Fin r', (c i.1 * c' i.2) • Ψ (h i.1 * h' i.2) := by
    simp only [Representative.val, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul, smul_mul_smul_comm]
  rw [e, act_finite hb hg, act_representative hb hg, act_representative hb hg]
  simp only [Representative.twist, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul, smul_mul_smul_comm]

lemma act_sub (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hy : y ∈ specialization Ψ) :
    action Ψ g (x - y) = action Ψ g x - action Ψ g y := by
  have hy' : (-1 : P) • y ∈ specialization Ψ := Submodule.smul_mem _ _ hy
  rw [sub_eq_add_neg, ← neg_one_smul P y, act_add hb hg hx hy', act_smul hb hg _ hy, map_neg,
    map_one, neg_one_smul, ← sub_eq_add_neg]

lemma act_psi (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) (a : L) :
    action Ψ g (Ψ a) = Ψ a := by
  have e : Ψ a = ∑ _i : Unit, (1 : P) • Ψ a := by simp
  rw [e, act_finite hb hg (fun _ => (1 : P)) (fun _ => a)]; simp

lemma act_C (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) (a : P) :
    action Ψ g (C a) = C (g a) := by
  have e : ∀ b : P, (C b : MvPowerSeries (Fin m) P) = ∑ _i : Unit, b • Ψ 1 := by
    intro b; simp [smul_eq_C_mul]
  rw [e, act_finite hb hg (fun _ => a) (fun _ => (1 : L)), e]

lemma preserves_mul {g₁ g₂ : P ≃ₐ[k] P} (h₁ : SeriesPresentation Ψ g₁) (h₂ : SeriesPresentation Ψ g₂) : SeriesPresentation Ψ (g₁ * g₂) := by
  intro r c h
  rw [← h₂ r c h, ← h₁ r (fun s => g₂ (c s)) h]; rfl

lemma preserves_one : SeriesPresentation Ψ (1 : P ≃ₐ[k] P) := fun r c h => rfl

lemma preserves_inv {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) : SeriesPresentation Ψ g⁻¹ := by
  intro r c h
  have := hg r (fun s => g⁻¹ (c s)) h
  simp only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this ⊢
  exact this.symm

lemma act_act (hb : ∀ h, IsBounded (Ψ h)) {g₁ g₂ : P ≃ₐ[k] P} (h₁ : SeriesPresentation Ψ g₁) (h₂ : SeriesPresentation Ψ g₂)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) : action Ψ g₁ (action Ψ g₂ x) = action Ψ (g₁ * g₂) x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_representative Ψ hx
  rw [act_representative hb h₂, act_representative hb (preserves_mul h₁ h₂), Representative.twist, act_finite hb h₁]; rfl

lemma act_one (hb : ∀ h, IsBounded (Ψ h)) {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) :
    action Ψ 1 x = x := by
  obtain ⟨⟨r, c, h⟩, rfl⟩ := exists_representative Ψ hx
  rw [act_representative hb preserves_one]; rfl

lemma const_sum {η : L →ₐ[k] P} (hc : ∀ h, constantCoeff (Ψ h) = η h) {ι : Type} [Fintype ι]
    (c : ι → P) (h : ι → L) : constantCoeff (∑ i, c i • Ψ (h i)) = ∑ i, c i * η (h i) := by
  simp [map_sum, hc]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration
