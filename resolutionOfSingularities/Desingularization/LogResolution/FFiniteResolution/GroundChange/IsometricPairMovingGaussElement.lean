import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.IsometricExtensions.NormResidueField
open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm (residue residue_eq_residue_valuationSubring residue_mul residue_pow residue_sum residue_add residue_sub residue_one residue_zero residue_eq_zero_iff
  residue_ne_zero_iff)

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

private noncomputable def residueSubfield (K' : Subfield P) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P) where
  carrier := residue '' {x | x ∈ K' ∧ ‖x‖ ≤ 1}
  zero_mem' := ⟨0, ⟨K'.zero_mem, by simp⟩, residue_zero⟩
  one_mem' := ⟨1, ⟨K'.one_mem, by simp⟩, residue_one⟩
  add_mem' := by
    rintro _ _ ⟨a, ⟨ha, ha1⟩, rfl⟩ ⟨b, ⟨hb, hb1⟩, rfl⟩
    exact ⟨a + b, ⟨K'.add_mem ha hb, (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha1 hb1)⟩,
      residue_add ha1 hb1⟩
  mul_mem' := by
    rintro _ _ ⟨a, ⟨ha, ha1⟩, rfl⟩ ⟨b, ⟨hb, hb1⟩, rfl⟩
    exact ⟨a * b, ⟨K'.mul_mem ha hb, by rw [norm_mul]; exact mul_le_one₀ ha1 (norm_nonneg _) hb1⟩,
      residue_mul ha1 hb1⟩
  neg_mem' := by
    rintro _ ⟨a, ⟨ha, ha1⟩, rfl⟩
    exact ⟨-a, ⟨K'.neg_mem ha, by rw [norm_neg]; exact ha1⟩, Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.residue_neg ha1⟩
  inv_mem' := by
    rintro _ ⟨a, ⟨ha, ha1⟩, rfl⟩
    by_cases h1 : ‖a‖ = 1
    · have hi1 : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
      have ha0 : a ≠ 0 := by rintro rfl; simp at h1
      refine ⟨a⁻¹, ⟨K'.inv_mem ha, hi1⟩, ?_⟩
      have hm : residue a⁻¹ * residue a = 1 := by rw [← residue_mul hi1 ha1, inv_mul_cancel₀ ha0, residue_one]
      exact eq_inv_of_mul_eq_one_left hm
    · have h0 : residue a = 0 := (residue_eq_zero_iff ha1).2 (lt_of_le_of_ne ha1 h1)
      exact ⟨0, ⟨K'.zero_mem, by simp⟩, by rw [residue_zero, h0, inv_zero]⟩

private theorem residue_eq_of_norm_sub_lt_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residue x = residue y := by
  have hxy : ‖x - y‖ ≤ 1 := h.le
  have := (residue_eq_zero_iff hxy).2 h
  rw [residue_sub hx hy] at this
  exact sub_eq_zero.1 this

private theorem isAlgebraic_residue_of_norm_sum_lt_one {A : Type*} [Field A] [Algebra A (Desingularization.NonarchimedeanAnalysis.NormResidueField P)] (n : ℕ) (u : ℕ → P) (x : P) (hx : ‖x‖ ≤ 1)
    (hu : ∀ j, ‖u j‖ ≤ 1) (huA : ∀ j, ∃ a : A, algebraMap A (Desingularization.NonarchimedeanAnalysis.NormResidueField P) a = residue (u j)) (j₀ : ℕ) (hj₀ : j₀ < n)
    (hu1 : ‖u j₀‖ = 1) (hs : ‖∑ j ∈ Finset.range n, u j * x ^ j‖ < 1) : IsAlgebraic A (residue x) := by
  classical
  choose a ha using huA
  refine ⟨∑ j ∈ Finset.range n, Polynomial.monomial j (a j), ?_, ?_⟩
  · intro h
    have := congrArg (fun q => q.coeff j₀) h
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
      if_pos hj₀, Polynomial.coeff_zero] at this
    have h2 := ha j₀
    rw [this, map_zero] at h2
    exact ((residue_ne_zero_iff (hu j₀)).2 hu1) h2.symm
  · have hle : ∀ j ∈ Finset.range n, ‖u j * x ^ j‖ ≤ 1 := fun j _ => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (hu j) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)
    have hs0 := (residue_eq_zero_iff (hs.le)).2 hs
    rw [residue_sum _ _ hle] at hs0
    rw [map_sum]
    simp only [Polynomial.aeval_monomial, ha]
    rw [← hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [residue_mul (hu j) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx), residue_pow hx]

private theorem isAlgebraic_residue_mul_of_isAlgebraic (K' E : Subfield P) (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (ha : ∀ b ∈ E, b ≠ 0 → ∃ b' ∈ K', ‖b - b'‖ < ‖b‖) {b : P} (hb : IsAlgebraic E b) {d : P}
    (hd : d ∈ K') (hd0 : d ≠ 0) (hbd : ‖b * d‖ = 1) : IsAlgebraic (residueSubfield K') (residue (b * d)) := by
  classical
  obtain ⟨q, hq0, hqb⟩ := hb
  set n := q.natDegree + 1 with hn
  set h : ℕ → P := fun j => ((q.coeff j : E) : P) * d⁻¹ ^ j with hh
  obtain ⟨j₀, hj₀, hmax⟩ := (Finset.range n).exists_max_image (fun j => ‖h j‖)
    ⟨q.natDegree, by simp [hn]⟩
  have hlead : 0 < ‖h q.natDegree‖ := by
    have h1 : ((q.coeff q.natDegree : E) : P) ≠ 0 := by
      rw [Ne, ZeroMemClass.coe_eq_zero]; exact Polynomial.leadingCoeff_ne_zero.2 hq0
    have h2 : d⁻¹ ^ q.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero hd0)
    simp only [hh]; exact norm_pos_iff.2 (mul_ne_zero h1 h2)
  have hM : 0 < ‖h j₀‖ := lt_of_lt_of_le hlead (hmax _ (by simp [hn]))
  obtain ⟨δ, hδ, hδn⟩ := hval (‖h j₀‖⁻¹) (by positivity)
  have hδ0 : δ ≠ 0 := by rintro rfl; rw [norm_zero] at hδn; exact (inv_pos.2 hM).ne' hδn.symm
  set u : ℕ → P := fun j => δ * h j with hu_def
  have hu : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases hj : j ∈ Finset.range n
    · simp only [hu_def, norm_mul, hδn]
      rw [inv_mul_le_iff₀ hM, mul_one]; exact hmax j hj
    · have : q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [hn] at hj; omega)
      simp [hu_def, hh, this]
  have hu1 : ‖u j₀‖ = 1 := by simp only [hu_def, norm_mul, hδn]; exact inv_mul_cancel₀ hM.ne'
  have huA : ∀ j, ∃ a : residueSubfield K', algebraMap (residueSubfield K') (Desingularization.NonarchimedeanAnalysis.NormResidueField P) a = residue (u j) := by
    intro j
    by_cases hq : ((q.coeff j : E) : P) = 0
    · refine ⟨0, ?_⟩; simp [hu_def, hh, hq, residue_zero]
    · obtain ⟨e', he', hlt⟩ := ha _ (q.coeff j).2 hq
      set w := δ * e' * d⁻¹ ^ j with hw_def
      have hw : w ∈ K' := K'.mul_mem (K'.mul_mem hδ he') (K'.pow_mem (K'.inv_mem hd) _)
      have hpos : 0 < ‖δ * d⁻¹ ^ j‖ := norm_pos_iff.2 (mul_ne_zero hδ0 (pow_ne_zero _ (inv_ne_zero hd0)))
      have hclose : ‖u j - w‖ < ‖u j‖ := by
        have e1 : u j - w = δ * d⁻¹ ^ j * (((q.coeff j : E) : P) - e') := by
          simp only [hu_def, hh, hw_def]; ring
        have e2 : u j = δ * d⁻¹ ^ j * ((q.coeff j : E) : P) := by simp only [hu_def, hh]; ring
        rw [e1, e2, norm_mul (δ * d⁻¹ ^ j), norm_mul (δ * d⁻¹ ^ j)]
        exact mul_lt_mul_of_pos_left hlt hpos
      have hw1 : ‖w‖ ≤ 1 := by
        have : w = u j + -(u j - w) := by ring
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu j) ?_)
        rw [norm_neg]; exact (hclose.trans_le (hu j)).le
      refine ⟨⟨residue w, ⟨w, ⟨hw, hw1⟩, rfl⟩⟩, ?_⟩
      exact (residue_eq_of_norm_sub_lt_one (hu j) hw1 (lt_of_lt_of_le hclose (hu j))).symm
  have hdd : ∀ j : ℕ, d⁻¹ ^ j * d ^ j = 1 := fun j => by rw [← mul_pow, inv_mul_cancel₀ hd0, one_pow]
  have hsum : ∑ j ∈ Finset.range n, u j * (b * d) ^ j = δ * Polynomial.aeval b q := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    have : u j * (b * d) ^ j = δ * (((q.coeff j : E) : P) * b ^ j) * (d⁻¹ ^ j * d ^ j) := by
      simp only [hu_def, hh]; ring
    rw [this, hdd, mul_one]; rfl
  refine isAlgebraic_residue_of_norm_sum_lt_one n u (b * d) hbd.le hu huA j₀ (Finset.mem_range.1 hj₀) hu1 ?_
  rw [hsum, hqb, mul_zero, norm_zero]; exact one_pos

private theorem transcendental_residue_div_of_norm_sum_eq_iSup (K' : Subfield P) {Y c : P} {ρ : ℝ} (hc : c ∈ K') (hcn : ‖c‖ = ρ) (hρ : 0 < ρ)
    (hY : ‖Y‖ = ρ)
    (hG : ∀ (m : ℕ) (g : Fin m → K'), ‖∑ i, (g i : P) * Y ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ρ ^ (i : ℕ)) :
    Transcendental (residueSubfield K') (residue (Y / c)) := by
  classical
  rintro ⟨Q, hQ0, hQ⟩
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hcn; linarith
  have hx : ‖Y / c‖ = 1 := by rw [norm_div, hY, hcn, div_self hρ.ne']
  have hmem : ∀ j, ∃ a : P, a ∈ K' ∧ ‖a‖ ≤ 1 ∧ residue a = ((Q.coeff j : residueSubfield K') : Desingularization.NonarchimedeanAnalysis.NormResidueField P) := fun j => by
    obtain ⟨a, ⟨ha, ha1⟩, he⟩ := (Q.coeff j).2
    exact ⟨a, ha, ha1, he⟩
  choose a haK ha1 hres using hmem
  set n := Q.natDegree + 1 with hn
  let g : Fin n → K' := fun i => ⟨a i * c⁻¹ ^ (i : ℕ), K'.mul_mem (haK i) (K'.pow_mem (K'.inv_mem hc) _)⟩
  have h := hG n g
  have hsum : ∑ i : Fin n, ((g i : K') : P) * Y ^ (i : ℕ) = ∑ j ∈ Finset.range n, a j * (Y / c) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => a j * (Y / c) ^ j) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]; rw [div_pow, inv_pow]; ring
  have hle : ∀ j ∈ Finset.range n, ‖a j * (Y / c) ^ j‖ ≤ 1 := fun j _ => by
    rw [norm_mul, norm_pow, hx, one_pow, mul_one]; exact ha1 j
  have hlt : ‖∑ j ∈ Finset.range n, a j * (Y / c) ^ j‖ < 1 := by
    have hr : residue (∑ j ∈ Finset.range n, a j * (Y / c) ^ j) = 0 := by
      rw [residue_sum _ _ hle]
      rw [Polynomial.aeval_eq_sum_range] at hQ
      rw [← hQ]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [residue_mul (ha1 j) (by rw [norm_pow, hx, one_pow]), residue_pow hx.le, hres j, Algebra.smul_def]; rfl
    exact (residue_eq_zero_iff (Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one hle)).1 hr
  have hlc : ‖a Q.natDegree‖ = 1 := by
    refine (residue_ne_zero_iff (ha1 _)).1 ?_
    rw [hres, Ne, ZeroMemClass.coe_eq_zero]; exact Polynomial.leadingCoeff_ne_zero.2 hQ0
  have hge : 1 ≤ ⨆ i, ‖((g i : K') : P)‖ * ρ ^ (i : ℕ) := by
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) ⟨Q.natDegree, by simp [hn]⟩)
    simp only [g, norm_mul, norm_pow, norm_inv, hcn, hlc]
    rw [one_mul, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
  rw [hsum] at h; linarith

private theorem norm_sum_mul_pow_eq_iSup_of_isAlgebraic (K' E L : Subfield P) (hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (ha : ∀ b ∈ E, b ≠ 0 → ∃ b' ∈ K', ‖b - b'‖ < ‖b‖) (hL : ∀ x ∈ L, IsAlgebraic E x) {Z c : P} {ρ : ℝ}
    (hc : c ∈ K') (hcn : ‖c‖ = ρ) (hρ : 0 < ρ) (hZ : ‖Z‖ = ρ)
    (htr : Transcendental (residueSubfield K') (residue (Z / c))) (m : ℕ) (g : Fin m → L) :
    ‖∑ i, (g i : P) * Z ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ρ ^ (i : ℕ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hbdd : BddAbove (Set.range fun i : Fin m => ‖(g i : P)‖ * ρ ^ (i : ℕ)) := Finite.bddAbove_range _
  have hle : ‖∑ i, (g i : P) * Z ^ (i : ℕ)‖ ≤ ⨆ i, ‖(g i : P)‖ * ρ ^ (i : ℕ) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    · exact le_ciSup_of_le hbdd ⟨0, hm⟩ (by positivity)
    · intro i _; rw [norm_mul, norm_pow, hZ]; exact le_ciSup hbdd i
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i : Fin m => ‖(g i : P)‖ * ρ ^ (i : ℕ))
  have hM : (⨆ i, ‖(g i : P)‖ * ρ ^ (i : ℕ)) = ‖(g i₀ : P)‖ * ρ ^ (i₀ : ℕ) :=
    le_antisymm (ciSup_le hi₀) (le_ciSup hbdd i₀)
  rw [hM] at hlt
  set M := ‖(g i₀ : P)‖ * ρ ^ (i₀ : ℕ) with hM_def
  have hMpos : 0 < M := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨δ, hδ, hδn⟩ := hval M⁻¹ (by positivity)
  have hδ0 : δ ≠ 0 := by rintro rfl; rw [norm_zero] at hδn; exact (inv_pos.2 hMpos).ne' hδn.symm
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hcn; linarith
  set u : ℕ → P := fun j => if h : j < m then δ * (g ⟨j, h⟩ : P) * c ^ j else 0 with hu_def
  have hun : ∀ i : Fin m, ‖u i‖ = M⁻¹ * (‖(g i : P)‖ * ρ ^ (i : ℕ)) := by
    intro i
    simp only [hu_def, dif_pos i.2, norm_mul, norm_pow, hδn, hcn]
    ring
  have hu : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases hj : j < m
    · rw [show j = ((⟨j, hj⟩ : Fin m) : ℕ) from rfl, hun, inv_mul_le_iff₀ hMpos, mul_one]; exact hi₀ _
    · simp [hu_def, hj]
  have hu1 : ‖u i₀‖ = 1 := by rw [hun]; exact inv_mul_cancel₀ hMpos.ne'
  have huA : ∀ j, ∃ a : algebraicClosure (residueSubfield K') (Desingularization.NonarchimedeanAnalysis.NormResidueField P), algebraMap _ (Desingularization.NonarchimedeanAnalysis.NormResidueField P) a = residue (u j) := by
    intro j
    by_cases h1 : ‖u j‖ = 1
    · have hj : j < m := by
        by_contra hj; simp [hu_def, hj] at h1
      have hgA := hL _ (g ⟨j, hj⟩).2
      have hd : δ * c ^ j ∈ K' := K'.mul_mem hδ (K'.pow_mem hc _)
      have hd0 : δ * c ^ j ≠ 0 := mul_ne_zero hδ0 (pow_ne_zero _ hc0)
      have hbd : (g ⟨j, hj⟩ : P) * (δ * c ^ j) = u j := by simp only [hu_def, dif_pos hj]; ring
      have := isAlgebraic_residue_mul_of_isAlgebraic K' E hval ha hgA hd hd0 (by rw [hbd]; exact h1)
      rw [hbd] at this
      exact ⟨⟨residue (u j), mem_algebraicClosure_iff.2 this⟩, rfl⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, residue_eq_zero_iff (hu j)]; exact lt_of_le_of_ne (hu j) h1
  have hx : ‖Z / c‖ ≤ 1 := by rw [norm_div, hZ, hcn, div_self hρ.ne']
  have hcc : ∀ j : ℕ, c ^ j * (c ^ j)⁻¹ = 1 := fun j => mul_inv_cancel₀ (pow_ne_zero _ hc0)
  have hsum : ∑ j ∈ Finset.range m, u j * (Z / c) ^ j = δ * ∑ i, (g i : P) * Z ^ (i : ℕ) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => u j * (Z / c) ^ j) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu_def, dif_pos i.2]
    rw [div_pow, div_eq_mul_inv]
    have : δ * (g i : P) * c ^ (i : ℕ) * (Z ^ (i : ℕ) * (c ^ (i : ℕ))⁻¹) =
        δ * ((g i : P) * Z ^ (i : ℕ)) * (c ^ (i : ℕ) * (c ^ (i : ℕ))⁻¹) := by ring
    rw [this, hcc, mul_one]
  have hs : ‖∑ j ∈ Finset.range m, u j * (Z / c) ^ j‖ < 1 := by
    rw [hsum, norm_mul, hδn, inv_mul_lt_iff₀ hMpos, mul_one]; exact hlt
  exact htr.algebraicClosure (isAlgebraic_residue_of_norm_sum_lt_one m u (Z / c) hx hu huA i₀ i₀.2 hu1 hs)

private theorem isAlgebraic_of_mem_sup_closure_singleton (E : Subfield P) (θ : P) (hθ : IsSeparable E θ) :
    ∀ x ∈ E ⊔ Subfield.closure {θ}, IsAlgebraic E x := by
  have hle : E ⊔ Subfield.closure {θ} ≤ (algebraicClosure E P).toSubfield := by
    refine sup_le (fun x hx => ?_) (Subfield.closure_le.2 ?_)
    · rw [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : E)
    · rw [Set.singleton_subset_iff, SetLike.mem_coe, IntermediateField.mem_toSubfield,
        mem_algebraicClosure_iff]
      exact hθ.isIntegral.isAlgebraic
  intro x hx
  have := hle hx
  rwa [IntermediateField.mem_toSubfield, mem_algebraicClosure_iff] at this

end

theorem existsIsometricPairMovingGaussElement : ExistsIsometricPairMovingGaussElement.{u} := by
  intro P _ _ K' Eplus Y₁ θ ρ' hρ hρ1 hval ha hYn hYg hθ
  classical
  set L := Eplus ⊔ Subfield.closure {θ} with hL_def
  have hLalg := isAlgebraic_of_mem_sup_closure_singleton Eplus θ hθ
  obtain ⟨c, hcK, hcn⟩ := hval ρ' hρ.le
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hcn; linarith
  have ht1 := transcendental_residue_div_of_norm_sum_eq_iSup K' hcK hcn hρ hYn hYg
  have hx1 : ‖Y₁ / c‖ ≤ 1 := by rw [norm_div, hYn, hcn, div_self hρ.ne']
  have hsplit : (Y₁ + c) / c = Y₁ / c + 1 := by rw [add_div, div_self hc0]
  have hres2 : residue ((Y₁ + c) / c) = residue (Y₁ / c) + 1 := by
    rw [hsplit, residue_add hx1 (by rw [norm_one]), residue_one]
  have ht2 : Transcendental (residueSubfield K') (residue ((Y₁ + c) / c)) := by
    intro h
    apply ht1
    have h' : residue ((Y₁ + c) / c) ∈ algebraicClosure (residueSubfield K') (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := mem_algebraicClosure_iff.2 h
    have := (algebraicClosure (residueSubfield K') (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).sub_mem h' (algebraicClosure (residueSubfield K') (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).one_mem
    rw [hres2, add_sub_cancel_right] at this
    exact mem_algebraicClosure_iff.1 this
  have hY2 : ‖Y₁ + c‖ = ρ' := by
    have hle : ‖(Y₁ + c) / c‖ ≤ 1 := by
      rw [hsplit]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 (by rw [norm_one]))
    have hne : residue ((Y₁ + c) / c) ≠ 0 := fun h0 => ht2 (h0 ▸ isAlgebraic_zero)
    have := (residue_ne_zero_iff hle).1 hne
    rw [norm_div, hcn, div_eq_one_iff_eq hρ.ne'] at this
    exact this
  have hG1 := norm_sum_mul_pow_eq_iSup_of_isAlgebraic K' Eplus L hval ha hLalg hcK hcn hρ hYn ht1
  have hG2 := norm_sum_mul_pow_eq_iSup_of_isAlgebraic K' Eplus L hval ha hLalg hcK hcn hρ hY2 ht2
  set φ₀ : L →+* P := L.subtype with hφ₀
  have hpoly : ∀ Z : P, (∀ (m : ℕ) (g : Fin m → L),
      ‖∑ i, (g i : P) * Z ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ρ' ^ (i : ℕ)) →
      ∀ Q : Polynomial L, ‖Q.eval₂ φ₀ Z‖ =
        ⨆ i : Fin (Q.natDegree + 1), ‖((Q.coeff (i : ℕ) : L) : P)‖ * ρ' ^ (i : ℕ) := by
    intro Z hG Q
    rw [Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => φ₀ (Q.coeff i) * Z ^ i)]
    exact hG _ (fun i => Q.coeff (i : ℕ))
  have hnorm : ∀ Q : Polynomial L, ‖Q.eval₂ φ₀ (Y₁ + c)‖ = ‖Q.eval₂ φ₀ Y₁‖ := fun Q => by
    rw [hpoly _ hG1, hpoly _ hG2]
  have hnz : ∀ Q : Polynomial L, Q ≠ 0 → Q.eval₂ φ₀ Y₁ ≠ 0 := by
    intro Q hQ h0
    have h := hpoly _ hG1 Q
    rw [h0, norm_zero] at h
    have h3 : ‖((Q.coeff Q.natDegree : L) : P)‖ * ρ' ^ Q.natDegree ≤ 0 := by
      rw [h]
      exact le_ciSup (f := fun i : Fin (Q.natDegree + 1) => ‖((Q.coeff (i : ℕ) : L) : P)‖ * ρ' ^ (i : ℕ))
        (Finite.bddAbove_range _) ⟨Q.natDegree, by omega⟩
    have hlc : ((Q.coeff Q.natDegree : L) : P) ≠ 0 := by
      rw [Ne, ZeroMemClass.coe_eq_zero]; exact Polynomial.leadingCoeff_ne_zero.2 hQ
    have h4 : 0 < ‖((Q.coeff Q.natDegree : L) : P)‖ * ρ' ^ Q.natDegree :=
      mul_pos (norm_pos_iff.2 hlc) (pow_pos hρ _)
    linarith
  have hnzb : ∀ Q : Polynomial L, Q ≠ 0 → Q.eval₂ φ₀ (Y₁ + c) ≠ 0 := by
    intro Q hQ h
    have := hnorm Q; rw [h, norm_zero] at this
    exact hnz Q hQ (norm_eq_zero.1 this.symm)
  set ψA := Polynomial.eval₂RingHom φ₀ Y₁ with hψA
  set ψB := Polynomial.eval₂RingHom φ₀ (Y₁ + c) with hψB
  have hA : nonZeroDivisors (Polynomial L) ≤ (nonZeroDivisors P).comap ψA := fun Q hQ =>
    mem_nonZeroDivisors_of_ne_zero (hnz Q (nonZeroDivisors.ne_zero hQ))
  have hB : nonZeroDivisors (Polynomial L) ≤ (nonZeroDivisors P).comap ψB := fun Q hQ =>
    mem_nonZeroDivisors_of_ne_zero (hnzb Q (nonZeroDivisors.ne_zero hQ))
  set gA := RatFunc.liftRingHom ψA hA with hgA
  set gB := RatFunc.liftRingHom ψB hB with hgB
  let _ : NormedField (RatFunc L) := NormedField.induced (RatFunc L) P gA gA.injective
  have hgBn : ∀ x : RatFunc L, ‖gB x‖ = ‖x‖ := by
    intro x
    show ‖gB x‖ = ‖gA x‖
    rw [hgA, hgB, RatFunc.liftRingHom_apply, RatFunc.liftRingHom_apply, norm_div, norm_div]
    simp only [hψA, hψB, Polynomial.coe_eval₂RingHom, hnorm]
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hcomm⟩ :=
    Desingularization.LogResolution.AlgClosedValuedFields.amalgamationProperty.{u} (RatFunc L) P P gA gB (fun x => ⟨rfl, hgBn x⟩)
  have hlift : ∀ (φ : Polynomial L →+* P) (hφ : nonZeroDivisors (Polynomial L) ≤ (nonZeroDivisors P).comap φ)
      (Q : Polynomial L), RatFunc.liftRingHom φ hφ (algebraMap _ (RatFunc L) Q) = φ Q := by
    intro φ hφ Q
    have := RatFunc.liftRingHom_apply_div φ hφ Q 1
    rwa [map_one, div_one, map_one, div_one] at this
  have hev : ∀ Q : Polynomial L, f₁ (ψA Q) = f₂ (ψB Q) := by
    intro Q
    have := congrArg (fun g : RatFunc L →+* S => g (algebraMap _ (RatFunc L) Q)) hcomm
    simp only [RingHom.comp_apply, hgA, hgB, hlift] at this
    exact this
  refine ⟨S, inferInstance, inferInstance, f₁, f₂, fun x => ⟨hf₁ x, hf₂ x⟩, ?_, ?_⟩
  · intro x hx
    have := hev (Polynomial.C ⟨x, hx⟩)
    simpa [hψA, hψB, hφ₀] using this
  · have hX : f₁ Y₁ = f₂ (Y₁ + c) := by simpa [hψA, hψB] using hev Polynomial.X
    rw [hX, map_add, add_sub_cancel_left, hf₂, hcn]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
