import Foliation.AllRanks.Global.Stages.RootChartFibreEtaleProof
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras

noncomputable section

namespace Foliation.AllRanks.Global.Stages

section

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

set_option linter.style.haveILetI false

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayE_mul (C : Subalgebra k E) {f h : E} (hf : f ∈ C) (hh : h ∈ C) (hf0 : f ≠ 0) (hh0 : h ≠ 0) :
    awayE C (f * h) = awayE (awayE C f) h := by
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx; exact subalgebra_le_awayE _ h (subalgebra_le_awayE C f hx)
    · rintro _ rfl
      rw [mul_inv]
      exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ h (inv_mem_awayE_self C f)) (inv_mem_awayE_self _ h)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · show awayE C f ≤ _
      refine Algebra.adjoin_le (Set.union_subset (subalgebra_le_awayE C (f * h)) ?_)
      rintro _ rfl
      have e1 : f⁻¹ = h * (f * h)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hh0, mul_one]
      rw [e1]; exact Subalgebra.mul_mem _ (subalgebra_le_awayE C _ hh) (inv_mem_awayE_self C _)
    · rintro _ rfl
      have e1 : h⁻¹ = f * (f * h)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
      rw [e1]; exact Subalgebra.mul_mem _ (subalgebra_le_awayE C _ hf) (inv_mem_awayE_self C _)

theorem awayE_comm (C : Subalgebra k E) {f h : E} (hf : f ∈ C) (hh : h ∈ C) (hf0 : f ≠ 0) (hh0 : h ≠ 0) :
    awayE (awayE C f) h = awayE (awayE C h) f := by
  rw [← awayE_mul C hf hh hf0 hh0, mul_comm, awayE_mul C hh hf hh0 hf0]

theorem autImage_awayE_eq (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (A : Subalgebra k E) (g : E) :
    autImage K σ (awayE A g) = awayE (autImage K σ A) (σ g) := by
  unfold autImage awayE
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, map_inv₀, Subalgebra.coe_map]
  rfl

theorem apply_mem_autImage_of_mem (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {A : Subalgebra k E} {x : E} (hx : x ∈ A) :
    σ x ∈ autImage K σ A := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

theorem autImage_one_subalgebra (K : IntermediateField k E) (A : Subalgebra k E) : autImage K (1 : E ≃ₐ[K] E) A = A := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem adjoin_awayE_union (A B : Subalgebra k E) {f h : E} (hf : f ∈ A) (hh : h ∈ B) (hf0 : f ≠ 0)
    (hh0 : h ≠ 0) :
    Algebra.adjoin k ((awayE A f : Set E) ∪ awayE B h) = awayE (Algebra.adjoin k ((A : Set E) ∪ B)) (f * h) := by
  have hAC : A ≤ Algebra.adjoin k ((A : Set E) ∪ B) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBC : B ≤ Algebra.adjoin k ((A : Set E) ∪ B) := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · show awayE A f ≤ _
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => subalgebra_le_awayE _ _ (hAC hx)) ?_)
      rintro _ rfl
      have e1 : f⁻¹ = h * (f * h)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hh0, mul_one]
      rw [e1]; exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ _ (hBC hh)) (inv_mem_awayE_self _ _)
    · show awayE B h ≤ _
      refine Algebra.adjoin_le (Set.union_subset (fun x hx => subalgebra_le_awayE _ _ (hBC hx)) ?_)
      rintro _ rfl
      have e1 : h⁻¹ = f * (f * h)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
      rw [e1]; exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ _ (hAC hf)) (inv_mem_awayE_self _ _)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · show Algebra.adjoin k ((A : Set E) ∪ B) ≤ _
      exact Algebra.adjoin_le (Set.union_subset
        (fun x hx => Algebra.subset_adjoin (Or.inl (subalgebra_le_awayE A f hx)))
        (fun x hx => Algebra.subset_adjoin (Or.inr (subalgebra_le_awayE B h hx))))
    · rintro _ rfl
      rw [mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (inv_mem_awayE_self A f)))
        (Algebra.subset_adjoin (Or.inr (inv_mem_awayE_self B h)))

theorem intermediateFieldAdjoin_awayE (C : Subalgebra k E) {f : E} (hf : f ∈ C) :
    IntermediateField.adjoin k (awayE C f : Set E) = IntermediateField.adjoin k (C : Set E) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hle : awayE C f ≤ (IntermediateField.adjoin k (C : Set E)).toSubalgebra := by
      refine Algebra.adjoin_le (Set.union_subset (fun y hy => IntermediateField.subset_adjoin k _ hy) ?_)
      rintro _ rfl
      show f⁻¹ ∈ IntermediateField.adjoin k (C : Set E)
      exact inv_mem (IntermediateField.subset_adjoin k _ hf)
    exact fun x hx => hle hx
  · exact IntermediateField.adjoin.mono k _ _ (fun y hy => subalgebra_le_awayE C f hy)

theorem normE_awayE (C : Subalgebra k E) {f : E} (hf : f ∈ C) (hf0 : f ≠ 0) :
    normE (awayE C f) = awayE (normE C) f := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hi, ha⟩ := (mem_normE_iff_isIntegral_mem_adjoin _ x).1 hx
    letI : Algebra C (awayE C f) := (Subalgebra.inclusion (subalgebra_le_awayE C f)).toRingHom.toAlgebra
    haveI := awayE_isLocalization_away C f hf hf0
    haveI : IsScalarTower C (awayE C f) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨f, hf⟩ : C)) x hi
    have hsm : ((⟨(⟨f, hf⟩ : C) ^ n, n, rfl⟩ : Submonoid.powers (⟨f, hf⟩ : C)) • x) = f ^ n * x := by
      rw [Submonoid.smul_def, Algebra.smul_def]; rfl
    rw [hsm] at hm
    have h1 : f ^ n * x ∈ normE C := by
      refine (mem_normE_iff_isIntegral_mem_adjoin _ _).2 ⟨hm, ?_⟩
      rw [intermediateFieldAdjoin_awayE C hf] at ha
      exact mul_mem (pow_mem (IntermediateField.subset_adjoin k _ hf) n) ha
    have e1 : x = f ^ n * x * (f⁻¹) ^ n := by
      rw [inv_pow, mul_comm (f ^ n) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf0), mul_one]
    rw [e1]
    exact (awayE (normE C) f).mul_mem (subalgebra_le_awayE _ f h1) ((awayE (normE C) f).pow_mem (inv_mem_awayE_self _ f) n)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun x hx => normE_mono (subalgebra_le_awayE C f) hx
    · rintro _ rfl; exact subalgebra_le_normE _ (inv_mem_awayE_self C f)

theorem fibreProductNormalization_awayE (K : IntermediateField k E) (A1 A2 : Subalgebra k E) (σ : E ≃ₐ[K] E) {g1 g2 : E}
    (hg1 : g1 ∈ A1) (hg2 : g2 ∈ A2) (hg10 : g1 ≠ 0) (hg20 : g2 ≠ 0) :
    fibreProductNormalization K (awayE A1 g1) (awayE A2 g2) σ = awayE (fibreProductNormalization K A1 A2 σ) (g1 * σ g2) := by
  have hσg2 : σ g2 ∈ autImage K σ A2 := apply_mem_autImage_of_mem K σ hg2
  have hσ0 : σ g2 ≠ 0 := (map_ne_zero σ).2 hg20
  have hm : g1 * σ g2 ∈ Algebra.adjoin k ((A1 : Set E) ∪ autImage K σ A2) :=
    Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hg1)) (Algebra.subset_adjoin (Or.inr hσg2))
  unfold fibreProductNormalization
  rw [autImage_awayE_eq K σ A2 g2, adjoin_awayE_union A1 (autImage K σ A2) hg1 hσg2 hg10 hσ0,
    normE_awayE _ hm (mul_ne_zero hg10 hσ0)]

theorem isEtaleOver_awayE_awayE {A T : Subalgebra k E} (h : IsEtaleOver A T) {f : E} (hf : f ∈ A) (hf0 : f ≠ 0) :
    IsEtaleOver (awayE A f) (awayE T f) := by
  obtain ⟨hAT, he⟩ := h
  exact ⟨EtaleBaseChange.subalgebraAway_mono hAT f, EtaleBaseChange.isEtaleInclusion_subalgebraAway_mono hAT f hf hf0 he⟩

theorem ne_zero_of_not_mem_idealSet_ideal {D : Subalgebra k E} {P : Ideal D} {h : E} (hh : h ∉ idealSet P) : h ≠ 0 := by
  rintro rfl; exact hh (zero_mem_idealSet P)

theorem not_mem_idealSet_of_not_mem_comap {D0 D : Subalgebra k E} (hle : D0 ≤ D) (P : Ideal D) {h : E} (hh : h ∈ D0)
    (hn : h ∉ idealSet (P.comap (Subalgebra.inclusion hle))) : h ∉ idealSet P := by
  intro hP
  rw [idealSet_comap_inclusion_eq_inter hle P] at hn
  exact hn ⟨hP, hh⟩

theorem isEtaleOverAt_fibreProductNormalization_awayE_of_eq (K : IntermediateField k E) (A1 A2 D0 D : Subalgebra k E) (σ : E ≃ₐ[K] E) {g1 g2 : E}
    (hg1 : g1 ∈ A1) (hg2 : g2 ∈ A2) (hg10 : g1 ≠ 0) (hg20 : g2 ≠ 0) (hD : D = awayE D0 (g1 * σ g2))
    (hIH : ∀ P0 : Ideal D0, P0.IsPrime → IsEtaleOverAt A1 D0 (idealSet P0) ∧ IsEtaleOverAt (autImage K σ A2) D0 (idealSet P0))
    (P : Ideal D) (hP : P.IsPrime) :
    IsEtaleOverAt (awayE A1 g1) D (idealSet P) ∧ IsEtaleOverAt (autImage K σ (awayE A2 g2)) D (idealSet P) := by
  subst hD
  have hσ0 : σ g2 ≠ 0 := (map_ne_zero σ).2 hg20
  have hf0 : g1 * σ g2 ≠ 0 := mul_ne_zero hg10 hσ0
  have hle := subalgebra_le_awayE D0 (g1 * σ g2)
  have hP0 : (P.comap (Subalgebra.inclusion hle)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨⟨hA1, h, hhD0, hhP0, hEt⟩, ⟨hA2, h', hh'D0, hh'P0, hEt'⟩⟩ := hIH _ hP0
  have hg1D : g1 ∈ D0 := hA1 hg1
  have hg2D : σ g2 ∈ D0 := hA2 (apply_mem_autImage_of_mem K σ hg2)
  have hfD : g1 * σ g2 ∈ D0 := D0.mul_mem hg1D hg2D
  have hh0 : h ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hhP0
  have hh'0 : h' ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hh'P0
  rw [autImage_awayE_eq K σ A2 g2]
  constructor
  · refine ⟨?_, h, subalgebra_le_awayE _ _ hhD0, not_mem_idealSet_of_not_mem_comap hle P hhD0 hhP0, ?_⟩
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hle (hA1 hx)) ?_)
      rintro _ rfl
      have e1 : g1⁻¹ = σ g2 * (g1 * σ g2)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hσ0, mul_one]
      rw [e1]; exact Subalgebra.mul_mem _ (hle hg2D) (inv_mem_awayE_self _ _)
    · rw [awayE_comm D0 hfD hhD0 hf0 hh0]
      have hT1 : g1 ∈ awayE D0 h := subalgebra_le_awayE _ _ hg1D
      have hT2 : σ g2 ∈ awayE D0 h := subalgebra_le_awayE _ _ hg2D
      rw [awayE_mul (awayE D0 h) hT1 hT2 hg10 hσ0]
      exact isEtaleOver_trans (isEtaleOver_awayE_awayE hEt hg1 hg10)
        (isEtaleOver_awayE _ _ (subalgebra_le_awayE _ _ hT2) hσ0)
  · refine ⟨?_, h', subalgebra_le_awayE _ _ hh'D0, not_mem_idealSet_of_not_mem_comap hle P hh'D0 hh'P0, ?_⟩
    · refine Algebra.adjoin_le (Set.union_subset (fun x hx => hle (hA2 hx)) ?_)
      rintro _ rfl
      have e1 : (σ g2)⁻¹ = g1 * (g1 * σ g2)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hg10, one_mul]
      rw [e1]; exact Subalgebra.mul_mem _ (hle hg1D) (inv_mem_awayE_self _ _)
    · rw [awayE_comm D0 hfD hh'D0 hf0 hh'0]
      have hT1 : g1 ∈ awayE D0 h' := subalgebra_le_awayE _ _ hg1D
      have hT2 : σ g2 ∈ awayE D0 h' := subalgebra_le_awayE _ _ hg2D
      rw [mul_comm g1 (σ g2), awayE_mul (awayE D0 h') hT2 hT1 hσ0 hg10]
      exact isEtaleOver_trans (isEtaleOver_awayE_awayE hEt' (apply_mem_autImage_of_mem K σ hg2) hσ0)
        (isEtaleOver_awayE _ _ (subalgebra_le_awayE _ _ hT1) hg10)

theorem isEtaleOverAt_fibreProductNormalization_awayE (K : IntermediateField k E) (A1 A2 : Subalgebra k E) (σ : E ≃ₐ[K] E) {g1 g2 : E}
    (hg1 : g1 ∈ A1) (hg2 : g2 ∈ A2) (hg10 : g1 ≠ 0) (hg20 : g2 ≠ 0)
    (hIH : ∀ P0 : Ideal (fibreProductNormalization K A1 A2 σ), P0.IsPrime →
      IsEtaleOverAt A1 (fibreProductNormalization K A1 A2 σ) (idealSet P0) ∧ IsEtaleOverAt (autImage K σ A2) (fibreProductNormalization K A1 A2 σ) (idealSet P0))
    (P : Ideal (fibreProductNormalization K (awayE A1 g1) (awayE A2 g2) σ)) (hP : P.IsPrime) :
    IsEtaleOverAt (awayE A1 g1) (fibreProductNormalization K (awayE A1 g1) (awayE A2 g2) σ) (idealSet P) ∧
    IsEtaleOverAt (autImage K σ (awayE A2 g2)) (fibreProductNormalization K (awayE A1 g1) (awayE A2 g2) σ) (idealSet P) :=
  isEtaleOverAt_fibreProductNormalization_awayE_of_eq K A1 A2 (fibreProductNormalization K A1 A2 σ) _ σ hg1 hg2 hg10 hg20 (fibreProductNormalization_awayE K A1 A2 σ hg1 hg2 hg10 hg20) hIH P hP

theorem one_not_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) : (1 : E) ∉ idealSet Q := by
  rintro ⟨y, hy, hy1⟩
  have e1 : y = 1 := Subtype.ext hy1
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e1 ▸ hy))

theorem isEtaleOver_awayE_one (B : Subalgebra k E) : IsEtaleOver B (awayE B 1) :=
  isEtaleOver_awayE B 1 B.one_mem one_ne_zero

theorem mem_fracE_of_le {A B : Subalgebra k E} (h : A ≤ B) {x : E} (hx : x ∈ fracE A) : x ∈ fracE B := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem field_mem_fracE_autImage (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {B : Subalgebra k E}
    (hK : ∀ a : K, (a : E) ∈ fracE B) : ∀ a : K, (a : E) ∈ fracE (autImage K σ B) := by
  intro a
  obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hK a
  refine ⟨σ x, apply_mem_autImage_of_mem K σ hx, σ y, apply_mem_autImage_of_mem K σ hy, (map_ne_zero σ).2 hy0, ?_⟩
  have e1 : σ (a : E) = a := σ.commutes a
  rw [← e1, hxy, map_div₀]

theorem isEtaleChart_of_isEtaleOver (K : IntermediateField k E) (CS : ChartFamily k E) {B : Subalgebra k E}
    (hB : IsNormalDomE B) (hK : ∀ a : K, (a : E) ∈ fracE B) (c : CS.ι) (τ : E ≃ₐ[K] E)
    (h : IsEtaleOver (autImage K τ (CS.chart c)) B) : IsEtaleChart K CS B := by
  refine ⟨hB, hK, fun Q hQ => ⟨c, τ, B, Q, hQ, le_rfl, h.1, hB, ?_, ?_, ?_⟩⟩
  · exact Set.inter_eq_left.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  · exact ⟨le_rfl, 1, B.one_mem, one_not_mem_idealSet hQ, isEtaleOver_awayE_one B⟩
  · exact ⟨h.1, 1, B.one_mem, one_not_mem_idealSet hQ, isEtaleOver_trans h (isEtaleOver_awayE_one B)⟩

theorem spanIn_le_spanIn_awayE {D : Subalgebra k E} {h : E} {S : Set E} {x : E} (hx : x ∈ spanIn D S) :
    x ∈ spanIn (awayE D h) S := by
  have hx' : x ∈ Submodule.span D S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span (awayE D h) S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span (awayE D h) S).add_mem ha hb
  | smul c a _ ha =>
    have e1 : c • a = (⟨c, subalgebra_le_awayE D h c.2⟩ : awayE D h) • a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e1]; exact Submodule.smul_mem _ _ ha

theorem exists_pow_mul_mem_spanIn_of_awayE {D : Subalgebra k E} {h : E} (hh : h ∈ D) (hh0 : h ≠ 0) {S : Set E} {y : E}
    (hy : y ∈ spanIn (awayE D h) S) : ∃ N : ℕ, h ^ N * y ∈ spanIn D S := by
  have hy' : y ∈ Submodule.span (awayE D h) S := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact (Submodule.span D S).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨n + m, ?_⟩
    have e1 : h ^ (n + m) * (a + b) =
        (⟨h ^ m, pow_mem hh m⟩ : D) • (h ^ n * a) + (⟨h ^ n, pow_mem hh n⟩ : D) • (h ^ m * b) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]; ring
    rw [e1]
    exact (Submodule.span D S).add_mem (Submodule.smul_mem _ _ hn) (Submodule.smul_mem _ _ hm)
  | smul c a _ ha =>
    obtain ⟨d, hd, m, hc⟩ := exists_eq_div_pow_of_mem_awayE D h hh c.2
    obtain ⟨n, hn⟩ := ha
    refine ⟨m + n, ?_⟩
    have e1 : h ^ (m + n) * (c • a) = (⟨d, hd⟩ : D) • (h ^ n * a) := by
      have hu : h ^ m * (h ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hh0)
      rw [Subalgebra.smul_def, Subalgebra.smul_def, hc, div_eq_mul_inv, pow_add]
      linear_combination (h ^ n * a * d) * hu
    rw [e1]
    exact Submodule.smul_mem _ _ hn

theorem spanIn_eq_of_local_awayE {D : Subalgebra k E} {S1 S2 : Set E}
    (hloc : ∀ M : Ideal D, M.IsMaximal →
      ∃ h ∈ D, h ∉ idealSet M ∧ h ≠ 0 ∧ spanIn (awayE D h) S1 = spanIn (awayE D h) S2) :
    spanIn D S1 = spanIn D S2 := by
  have key : ∀ {T1 T2 : Set E}, (∀ M : Ideal D, M.IsMaximal →
      ∃ h ∈ D, h ∉ idealSet M ∧ h ≠ 0 ∧ spanIn (awayE D h) T1 = spanIn (awayE D h) T2) →
      spanIn D T1 ⊆ spanIn D T2 := by
    intro T1 T2 hl x hx
    let I : Ideal D :=
      { carrier := {d | (d : E) * x ∈ Submodule.span D T2}
        add_mem' := fun {a b} ha hb => by
          show ((a + b : D) : E) * x ∈ Submodule.span D T2
          rw [Subalgebra.coe_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show ((0 : D) : E) * x ∈ Submodule.span D T2
          rw [Subalgebra.coe_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c d hd => by
          show ((c • d : D) : E) * x ∈ Submodule.span D T2
          have h2 := Submodule.smul_mem (Submodule.span D T2) c hd
          rw [Subalgebra.smul_def] at h2
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]; exact h2 }
    have hI : I = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      obtain ⟨h, hhD, hhM, hh0, heq⟩ := hl M hM
      have h1 : x ∈ spanIn (awayE D h) T2 := heq ▸ spanIn_le_spanIn_awayE hx
      obtain ⟨N, hN⟩ := exists_pow_mul_mem_spanIn_of_awayE hhD hh0 h1
      have h2 : (⟨h, hhD⟩ : D) ^ N ∈ I := by
        show (((⟨h, hhD⟩ : D) ^ N : D) : E) * x ∈ Submodule.span D T2
        rw [SubmonoidClass.coe_pow]; exact hN
      have h3 := hM.isPrime.mem_of_pow_mem N (hIM h2)
      exact hhM ⟨_, h3, rfl⟩
    have h1 : (1 : D) ∈ I := hI ▸ Submodule.mem_top
    have h2 : ((1 : D) : E) * x ∈ Submodule.span D T2 := h1
    rw [Subalgebra.coe_one, one_mul] at h2
    exact h2
  exact Set.Subset.antisymm (key hloc)
    (key fun M hM => by obtain ⟨h, a, b, c, d⟩ := hloc M hM; exact ⟨h, a, b, c, d.symm⟩)

end

end Foliation.AllRanks.Global.Stages

end
