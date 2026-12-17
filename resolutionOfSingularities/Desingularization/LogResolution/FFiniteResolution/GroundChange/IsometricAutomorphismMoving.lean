import Desingularization.LogResolution.FFiniteResolution.GroundChange.TaylorSeriesResidues
import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.NonstandardHull
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.HahnEmbedding.ResidueAutomorphism
open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Polynomial
open Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm (residue residue_mul residue_pow residue_sum residue_add residue_one residue_zero residue_eq_zero_iff residue_ne_zero_iff)

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence.MaximalValuedFieldIsometry

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N]

noncomputable def residueSubfield (K' : Subfield N) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField N) where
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

theorem isAlgebraic_residue_of_norm_sum_lt_one {A : Type*} [Field A] [Algebra A (Desingularization.NonarchimedeanAnalysis.NormResidueField N)] (n : ℕ) (u : ℕ → N) (x : N) (hx : ‖x‖ ≤ 1)
    (hu : ∀ j, ‖u j‖ ≤ 1) (huA : ∀ j, ∃ a : A, algebraMap A (Desingularization.NonarchimedeanAnalysis.NormResidueField N) a = residue (u j)) (j₀ : ℕ) (hj₀ : j₀ < n)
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

theorem isAlgebraic_residue_of_isAlgebraic (K : Subfield N) {y : N} (hy : IsAlgebraic K y) (hy1 : ‖y‖ ≤ 1) :
    IsAlgebraic (residueSubfield K) (residue y) := by
  classical
  by_cases hlt : ‖y‖ < 1
  · rw [(residue_eq_zero_iff hy1).2 hlt]; exact isAlgebraic_zero
  obtain ⟨q, hq0, hqy⟩ := hy
  set n := q.natDegree + 1 with hn
  obtain ⟨j₀, hj₀, hmax⟩ := (Finset.range n).exists_max_image (fun j => ‖((q.coeff j : K) : N)‖)
    ⟨q.natDegree, by simp [hn]⟩
  have hlead : 0 < ‖((q.coeff q.natDegree : K) : N)‖ := by
    rw [norm_pos_iff, Ne, ZeroMemClass.coe_eq_zero]; exact Polynomial.leadingCoeff_ne_zero.2 hq0
  have hM : 0 < ‖((q.coeff j₀ : K) : N)‖ := lt_of_lt_of_le hlead (hmax _ (by simp [hn]))
  set c : N := ((q.coeff j₀ : K) : N) with hc
  set u : ℕ → N := fun j => ((q.coeff j : K) : N) / c with hu_def
  have hu : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases hj : j ∈ Finset.range n
    · simp only [hu_def, norm_div]; exact div_le_one_of_le₀ (hmax j hj) (norm_nonneg _)
    · have : q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [hn] at hj; omega)
      simp [hu_def, this]
  have hu1 : ‖u j₀‖ = 1 := by simp only [hu_def, norm_div]; exact div_self hM.ne'
  have huA : ∀ j, ∃ a : residueSubfield K, algebraMap (residueSubfield K) (Desingularization.NonarchimedeanAnalysis.NormResidueField N) a = residue (u j) := by
    intro j
    have hmem : u j ∈ K := K.div_mem (q.coeff j).2 (q.coeff j₀).2
    exact ⟨⟨residue (u j), ⟨u j, ⟨hmem, hu j⟩, rfl⟩⟩, rfl⟩
  have hsum : ∑ j ∈ Finset.range n, u j * y ^ j = c⁻¹ * Polynomial.aeval y q := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    show ((q.coeff j : K) : N) / c * y ^ j = c⁻¹ * (((q.coeff j : K) : N) * y ^ j)
    ring
  exact isAlgebraic_residue_of_norm_sum_lt_one n u y hy1 hu huA j₀ (Finset.mem_range.1 hj₀) hu1
    (by rw [hsum, hqy, mul_zero, norm_zero]; exact one_pos)

theorem transcendental_residue_of_not_exists_monic (K : Subfield N) {t : N} (ht : ‖t‖ ≤ 1)
    (hne : ¬ ∃ f : Polynomial N, f.Monic ∧ (∀ i, f.coeff i ∈ K ∧ ‖f.coeff i‖ ≤ 1) ∧ ‖f.eval t‖ < 1) :
    Transcendental (residueSubfield K) (residue t) := by
  classical
  rintro ⟨Q0, hQSndZeroNe, hQ0⟩
  set Q := Q0 * Polynomial.C Q0.leadingCoeff⁻¹ with hQdef
  have hQm : Q.Monic := Polynomial.monic_mul_leadingCoeff_inv hQSndZeroNe
  have hQ : Polynomial.aeval (residue t) Q = 0 := by rw [hQdef, map_mul, hQ0, zero_mul]
  have hmem : ∀ j, ∃ a : N, a ∈ K ∧ ‖a‖ ≤ 1 ∧ residue a = ((Q.coeff j : residueSubfield K) : Desingularization.NonarchimedeanAnalysis.NormResidueField N) := fun j => by
    obtain ⟨a, ⟨ha, ha1⟩, he⟩ := (Q.coeff j).2
    exact ⟨a, ha, ha1, he⟩
  choose a haK ha1 hres using hmem
  set d := Q.natDegree with hd
  set g : Polynomial N := ∑ i ∈ Finset.range d, Polynomial.C (a i) * Polynomial.X ^ i with hg
  have hgdeg : g.degree < d := by
    rw [hg, ← Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (a k) * Polynomial.X ^ k) d]
    exact Polynomial.degree_sum_fin_lt _
  refine hne ⟨Polynomial.X ^ d + g, Polynomial.monic_X_pow_add hgdeg, fun i => ?_, ?_⟩
  · have hc : (Polynomial.X ^ d + g).coeff i = (if i = d then 1 else 0) + (if i ∈ Finset.range d then a i else 0) := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hg, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
    rw [hc]
    split_ifs with h1 h2 h2
    · simp [Finset.mem_range, h1] at h2
    · simp
    · simp only [zero_add]; exact ⟨haK i, ha1 i⟩
    · simp
  · have hle : ∀ k ∈ Finset.range d, ‖a k * t ^ k‖ ≤ 1 := fun k _ => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (ha1 k) (by positivity) (pow_le_one₀ (norm_nonneg _) ht)
    have hs1 : ‖∑ k ∈ Finset.range d, a k * t ^ k‖ ≤ 1 := Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one hle
    have htd : ‖t ^ d‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht
    have hev : (Polynomial.X ^ d + g).eval t = t ^ d + ∑ k ∈ Finset.range d, a k * t ^ k := by
      simp [hg, Polynomial.eval_finsetSum]
    rw [hev]
    refine (residue_eq_zero_iff ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le htd hs1))).1 ?_
    rw [residue_add htd hs1, residue_pow ht, residue_sum _ _ hle]
    have h2 := hQ
    rw [hQm.as_sum, map_add, map_sum, map_pow, Polynomial.aeval_X] at h2
    rw [← h2]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [residue_mul (ha1 k) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht), residue_pow ht, hres k, map_mul,
      map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl

theorem norm_sum_mul_pow_eq_of_transcendental (K K1 : Subfield N) (hK1 : ∀ y ∈ K1, IsAlgebraic K y) {s : N} (hs : ‖s‖ ≤ 1)
    (htr : Transcendental (residueSubfield K) (residue s)) (n : ℕ) (b : ℕ → N) (hb : ∀ i, b i ∈ K1) (j : ℕ) (hj : j < n)
    (hmax : ∀ i < n, ‖b i‖ ≤ ‖b j‖) : ‖∑ i ∈ Finset.range n, b i * s ^ i‖ = ‖b j‖ := by
  classical
  have hle : ‖∑ i ∈ Finset.range n, b i * s ^ i‖ ≤ ‖b j‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i hi
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans
      (hmax i (Finset.mem_range.1 hi))
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hbj : 0 < ‖b j‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  set u : ℕ → N := fun i => if i < n then b i / b j else 0 with hu_def
  have hu : ∀ i, ‖u i‖ ≤ 1 := by
    intro i; by_cases hi : i < n
    · simp only [hu_def, if_pos hi, norm_div]; exact div_le_one_of_le₀ (hmax i hi) (norm_nonneg _)
    · simp [hu_def, hi]
  have hu1 : ‖u j‖ = 1 := by simp only [hu_def, if_pos hj, norm_div]; exact div_self hbj.ne'
  have huA : ∀ i, ∃ a : algebraicClosure (residueSubfield K) (Desingularization.NonarchimedeanAnalysis.NormResidueField N), algebraMap _ (Desingularization.NonarchimedeanAnalysis.NormResidueField N) a = residue (u i) := by
    intro i
    have hmem : u i ∈ K1 := by
      by_cases hi : i < n
      · simp only [hu_def, if_pos hi]; exact K1.div_mem (hb i) (hb j)
      · simp only [hu_def, if_neg hi]; exact K1.zero_mem
    exact ⟨⟨residue (u i), mem_algebraicClosure_iff.2 (isAlgebraic_residue_of_isAlgebraic K (hK1 _ hmem) (hu i))⟩, rfl⟩
  have hsum : ∑ i ∈ Finset.range n, u i * s ^ i = (b j)⁻¹ * ∑ i ∈ Finset.range n, b i * s ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hu_def, if_pos (Finset.mem_range.1 hi), div_eq_mul_inv]; ring
  exact htr.algebraicClosure (isAlgebraic_residue_of_norm_sum_lt_one n u s hs hu huA j hj hu1 (by
    rw [hsum, norm_mul, norm_inv, inv_mul_lt_iff₀ hbj, mul_one]; exact hlt))

end

open Desingularization.LogResolution.AlgClosedValuedFields.SphericalCompleteness Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension in
theorem sphericallyComplete_normedUltrapower {L : Type u} [Field L] [IsAlgClosed L] (w : Valuation L ℝ≥0) :
    Desingularization.AbsorbingWords.SphericallyComplete (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) := by
  have := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.isAlgClosed_normedUltrapower w
  have h := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.sphericallyComplete_of_maximal (C := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) (Ω := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.nestedClosedBallsIntersect_normedUltrapower w) ⊤
    (fun z _ hz => ⟨z, by rw [show algebraMap (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) z = z from rfl, sub_self, norm_zero]; exact norm_pos_iff.2 hz⟩)
    (fun _ _ _ => le_top)
  intro S hS hmeet
  obtain ⟨c, hc⟩ := h ((fun a : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w × ℝ =>
      ((⟨a.1, IntermediateField.mem_top⟩ : (⊤ : IntermediateField (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w))), a.2)) '' S)
    (hS.image _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨p, hp1, hp2⟩ := hmeet a ha b hb
      exact ⟨⟨p, IntermediateField.mem_top⟩, by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hp1,
        by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hp2⟩)
  refine ⟨(c : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w), ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc _ ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this

open Desingularization.LogResolution.AlgClosedValuedFields.SphericalCompleteness Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension in
theorem exists_isMaximalValuedField_isometry (N : Type u) [NormedField N] [IsUltrametricDist N] :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P), Desingularization.LogResolution.FiberSystems.IsMaximalValuedField P ∧
      ∃ ι : N →+* P, ∀ y, ‖ι y‖ = ‖y‖ := by
  by_cases hnt : ∃ c : N, 1 < ‖c‖
  · obtain ⟨S, _, _, _, _, f, hf⟩ := Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed N
    obtain ⟨c, hc⟩ := hnt
    have hS : ∃ c : S, 1 < ‖c‖ := ⟨f c, by rw [hf]; exact hc⟩
    refine ⟨Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower (normValuation S), inferInstance, inferInstance,
      ⟨Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.isAlgClosed_normedUltrapower _, sphericallyComplete_normedUltrapower _, Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull.exists_normedUltrapower_norm_eq hS⟩, (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.diagonalEmbedding (normValuation S)).comp f,
      fun y => ?_⟩
    rw [RingHom.comp_apply, Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.norm_diagonalEmbedding]
    exact hf y
  · push Not at hnt
    have htriv : ∀ c : N, c ≠ 0 → ‖algebraMap N N c‖ = 1 := by
      intro c hc
      show ‖c‖ = 1
      refine le_antisymm (hnt c) ?_
      have h1 := hnt c⁻¹
      rw [norm_inv] at h1
      exact (inv_le_one₀ (norm_pos_iff.2 hc)).1 h1
    obtain ⟨Q, _, _, _, i, hQ, hi, -⟩ :=
      Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds (k := N) (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed) N htriv 0
    exact ⟨Q, inferInstance, inferInstance, ⟨hQ.ac, hQ.sph, hQ.onto⟩, i.toRingHom, fun y => hi y⟩

theorem liftRingHom_algebraMap {K1 L : Type*} [Field K1] [Field L] (φ : Polynomial K1 →+* L)
    (hφ : nonZeroDivisors (Polynomial K1) ≤ (nonZeroDivisors L).comap φ) (Q : Polynomial K1) :
    RatFunc.liftRingHom φ hφ (algebraMap _ (RatFunc K1) Q) = φ Q := by
  have := RatFunc.liftRingHom_apply_div φ hφ Q 1
  rwa [map_one, div_one, map_one, div_one] at this

theorem exists_liftRingHom_eval₂_add_eq {N : Type u} [Field N] (K1 : Subfield N) (c : K1) (s s' : N) (hs : s' = s + K1.subtype c)
    (h1 : nonZeroDivisors (Polynomial K1) ≤ (nonZeroDivisors N).comap (Polynomial.eval₂RingHom K1.subtype s))
    (h2 : nonZeroDivisors (Polynomial K1) ≤ (nonZeroDivisors N).comap (Polynomial.eval₂RingHom K1.subtype s'))
    (f : RatFunc K1) : ∃ f', RatFunc.liftRingHom (Polynomial.eval₂RingHom K1.subtype s') h2 f =
      RatFunc.liftRingHom (Polynomial.eval₂RingHom K1.subtype s) h1 f' := by
  refine ⟨algebraMap _ (RatFunc K1) (f.num.comp (Polynomial.X + Polynomial.C c)) /
    algebraMap _ (RatFunc K1) (f.denom.comp (Polynomial.X + Polynomial.C c)), ?_⟩
  rw [RatFunc.liftRingHom_apply, RatFunc.liftRingHom_apply_div]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_C, hs]

end ResidualIndependence.MaximalValuedFieldIsometry

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.MaximalValuedFieldIsometry in
theorem existsIsometricAutMoving : ExistsIsometricAutMoving.{u} := by
  intro N _ _ _ K K1 π x hKK1 halg hπK hπ0 hxn hne
  classical
  obtain ⟨P, _, _, hP, ι, hι⟩ := exists_isMaximalValuedField_isometry N
  have hπ1 : π ∈ K1 := hKK1 hπK
  have hπn : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  have htn : ‖x / π‖ = 1 := by rw [norm_div, hxn, div_self hπn.ne']
  have htr1 : Transcendental (residueSubfield K) (residue (x / π)) := transcendental_residue_of_not_exists_monic K htn.le hne
  have ht1n : ‖x / π + 1‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le htn.le (by rw [norm_one]))
  have htr2 : Transcendental (residueSubfield K) (residue (x / π + 1)) := by
    intro h
    apply htr1
    have hres2 : residue (x / π + 1) = residue (x / π) + 1 := by rw [residue_add htn.le (by rw [norm_one]), residue_one]
    have h' : residue (x / π + 1) ∈ algebraicClosure (residueSubfield K) (Desingularization.NonarchimedeanAnalysis.NormResidueField N) := mem_algebraicClosure_iff.2 h
    have := (algebraicClosure (residueSubfield K) (Desingularization.NonarchimedeanAnalysis.NormResidueField N)).sub_mem h' (algebraicClosure (residueSubfield K) (Desingularization.NonarchimedeanAnalysis.NormResidueField N)).one_mem
    rw [hres2, add_sub_cancel_right] at this
    exact mem_algebraicClosure_iff.1 this
  have hx : x = π * (x / π) := by rw [mul_div_cancel₀ _ hπ0]
  have hx2 : x + π = π * (x / π + 1) := by rw [mul_add, mul_one, ← hx]
  have hexp : ∀ (s : N) (Q : Polynomial K1), Q.eval₂ K1.subtype (π * s) =
      ∑ i ∈ Finset.range (Q.natDegree + 1), ((Q.coeff i : N) * π ^ i) * s ^ i := by
    intro s Q
    rw [Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((Q.coeff i : K1) : N) * (π * s) ^ i = _
    ring
  have hkey : ∀ Q : Polynomial K1, ‖Q.eval₂ K1.subtype (x + π)‖ = ‖Q.eval₂ K1.subtype x‖ ∧
      (Q ≠ 0 → Q.eval₂ K1.subtype x ≠ 0) := by
    intro Q
    set b : ℕ → N := fun i => (Q.coeff i : N) * π ^ i with hb
    have hbK : ∀ i, b i ∈ K1 := fun i => K1.mul_mem (Q.coeff i).2 (K1.pow_mem hπ1 _)
    obtain ⟨j, hj, hmax⟩ := (Finset.range (Q.natDegree + 1)).exists_max_image (fun i => ‖b i‖) ⟨0, by simp⟩
    have hmax' : ∀ i < Q.natDegree + 1, ‖b i‖ ≤ ‖b j‖ := fun i hi => hmax i (Finset.mem_range.2 hi)
    have hj' := Finset.mem_range.1 hj
    have e1 : ‖Q.eval₂ K1.subtype x‖ = ‖b j‖ := by
      rw [hx, hexp]; exact norm_sum_mul_pow_eq_of_transcendental K K1 halg htn.le htr1 _ b hbK j hj' hmax'
    have e2 : ‖Q.eval₂ K1.subtype (x + π)‖ = ‖b j‖ := by
      rw [hx2, hexp]; exact norm_sum_mul_pow_eq_of_transcendental K K1 halg ht1n htr2 _ b hbK j hj' hmax'
    refine ⟨e2.trans e1.symm, fun hQ h0 => ?_⟩
    have hlc : 0 < ‖b Q.natDegree‖ := by
      simp only [hb, norm_mul, norm_pow]
      refine mul_pos (norm_pos_iff.2 ?_) (pow_pos hπn _)
      rw [Ne, ZeroMemClass.coe_eq_zero]; exact Polynomial.leadingCoeff_ne_zero.2 hQ
    have := hmax' Q.natDegree (Nat.lt_succ_self _)
    rw [h0, norm_zero] at e1
    linarith
  have hnorm : ∀ Q : Polynomial K1, ‖Q.eval₂ K1.subtype (x + π)‖ = ‖Q.eval₂ K1.subtype x‖ :=
    fun Q => (hkey Q).1
  have hnzA : ∀ Q : Polynomial K1, Q ≠ 0 → Q.eval₂ K1.subtype x ≠ 0 := fun Q hQ => (hkey Q).2 hQ
  have hnzB : ∀ Q : Polynomial K1, Q ≠ 0 → Q.eval₂ K1.subtype (x + π) ≠ 0 := by
    intro Q hQ h
    have := hnorm Q; rw [h, norm_zero] at this
    exact hnzA Q hQ (norm_eq_zero.1 this.symm)
  have hA : nonZeroDivisors (Polynomial K1) ≤
      (nonZeroDivisors N).comap (Polynomial.eval₂RingHom K1.subtype x) := fun Q hQ =>
    mem_nonZeroDivisors_of_ne_zero (hnzA Q (nonZeroDivisors.ne_zero hQ))
  have hB : nonZeroDivisors (Polynomial K1) ≤
      (nonZeroDivisors N).comap (Polynomial.eval₂RingHom K1.subtype (x + π)) := fun Q hQ =>
    mem_nonZeroDivisors_of_ne_zero (hnzB Q (nonZeroDivisors.ne_zero hQ))
  set gA := RatFunc.liftRingHom (Polynomial.eval₂RingHom K1.subtype x) hA with hgA
  set gB := RatFunc.liftRingHom (Polynomial.eval₂RingHom K1.subtype (x + π)) hB with hgB
  have hgn : ∀ f : RatFunc K1, ‖gB f‖ = ‖gA f‖ := by
    intro f
    rw [hgA, hgB, RatFunc.liftRingHom_apply, RatFunc.liftRingHom_apply, norm_div, norm_div]
    simp only [Polynomial.coe_eval₂RingHom, hnorm]
  have hBA : ∀ f, ∃ f', gB f = gA f' :=
    exists_liftRingHom_eval₂_add_eq K1 ⟨π, hπ1⟩ x (x + π) rfl hA hB
  have hAB : ∀ f, ∃ f', gA f = gB f' :=
    exists_liftRingHom_eval₂_add_eq K1 (-⟨π, hπ1⟩) (x + π) x (by simp) hB hA
  set FA : RatFunc K1 →+* P := ι.comp gA with hFA
  set M : Subfield P := FA.fieldRange with hM
  set e : RatFunc K1 ≃+* M := FA.rangeRestrictFieldEquiv with he
  have hecoe : ∀ a, ((e a : M) : P) = ι (gA a) := fun a => rfl
  set σ : M →+* P := (ι.comp gB).comp e.symm.toRingHom with hσ
  have hσa : ∀ a, σ (e a) = ι (gB a) := fun a => by
    show ι (gB (e.symm (e a))) = ι (gB a)
    rw [e.symm_apply_apply]
  have hσn : ∀ m : M, ‖σ m‖ = ‖(m : P)‖ := by
    intro m
    obtain ⟨a, rfl⟩ := e.surjective m
    rw [hσa, hecoe, hι, hι, hgn]
  have hσr : Set.range σ = (M : Set P) := by
    ext z
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective m
      obtain ⟨f', hf'⟩ := hBA a
      rw [hσa, hf']
      exact RingHom.mem_fieldRange.2 ⟨f', rfl⟩
    · intro hz
      obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hz
      obtain ⟨f', hf'⟩ := hAB a
      refine ⟨e f', ?_⟩
      rw [hσa, ← hf']
      rfl
  obtain ⟨g, hg, hgσ⟩ := Desingularization.LogResolution.FiberSystems.isometryExtends P hP M σ hσn (Or.inr hσr)
  have hfix : ∀ a, g (ι (gA a)) = ι (gB a) := fun a => by
    rw [← hecoe, hgσ, hσa]
  have := hP.ac
  refine ⟨P, inferInstance, inferInstance, Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete hP.sph, hP.ac, ι, g, hι, hg,
    fun y hy => ?_, ?_⟩
  · have h := hfix (algebraMap (Polynomial K1) (RatFunc K1) (Polynomial.C (⟨y, hy⟩ : K1)))
    rw [hgA, hgB, liftRingHom_algebraMap, liftRingHom_algebraMap] at h
    simpa using h
  · have h := hfix (algebraMap (Polynomial K1) (RatFunc K1) Polynomial.X)
    rw [hgA, hgB, liftRingHom_algebraMap, liftRingHom_algebraMap] at h
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
    rw [h, map_add, add_sub_cancel_left, hι, hxn]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
