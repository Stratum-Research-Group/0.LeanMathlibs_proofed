import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RescaledComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem rescale_const_mul (a b : K) (F : MvPowerSeries σ K) :
    rescale (fun _ => a * b) F = rescale (fun _ => b) (rescale (fun _ => a) F) := by
  ext d; simp only [coeff_rescale_const, mul_pow]; ring

theorem rescaleComp_mul (q : PowerSeriesHom vk K σ) (a b f : K) : rescaleComp q (a * b) f = rescale (fun _ => b) (rescaleComp q a f) := by
  rw [rescaleComp_apply, rescaleComp_apply, rescale_const_mul]

theorem mvPowerSeriesCoeffsIn_mono {M M' : Subalgebra vk.integer K} (h : M ≤ M') : mvPowerSeriesCoeffsIn M σ ≤ mvPowerSeriesCoeffsIn M' σ := fun _ hF d => h (hF d)

structure MonicRootData (Sg : Set K) (θ : K) (g : Polynomial K) (h h' : K) : Prop where
  chartGerm : g.Monic
  gP : ∀ i, g.coeff i ∈ Algebra.adjoin vk.integer Sg
  gθ : g.eval θ = 0
  h0 : h ≠ 0
  h'B : h' ∈ Algebra.adjoin vk.integer (insert θ Sg)
  hh : h = h' * (Polynomial.derivative g).eval θ

theorem MonicRootData.derivative_eval_ne_zero {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} (D : MonicRootData (vk := vk) Sg θ g h h') :
    (Polynomial.derivative g).eval θ ≠ 0 := by
  intro h0; exact D.h0 (by rw [D.hh, h0, mul_zero])

theorem MonicRootData.mem_adjoin_insert {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} (D : MonicRootData (vk := vk) Sg θ g h h') :
    h ∈ Algebra.adjoin vk.integer (insert θ Sg) := by
  rw [D.hh]
  refine Subalgebra.mul_mem _ D.h'B ?_
  have hθB : θ ∈ Algebra.adjoin vk.integer (insert θ Sg) := Algebra.subset_adjoin (Set.mem_insert _ _)
  apply eval_mem_subalgebra_of_coeff_mem _ _ _ hθB
  intro i
  rw [Polynomial.coeff_derivative]
  have hPB : Algebra.adjoin vk.integer Sg ≤ Algebra.adjoin vk.integer (insert θ Sg) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  exact Subalgebra.mul_mem _ (hPB (D.gP _)) (by exact_mod_cast Subalgebra.natCast_mem _ (i + 1))

theorem adjoin_insert_root_le_comap_rescaleComp_pow (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (Sg : Set K) (hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg))
    {θ : K} {g : Polynomial K} {h h' : K} (D : MonicRootData (vk := vk) Sg θ g h h') (N : ℕ) (hN : 2 ≤ N) :
    Algebra.adjoin vk.integer (insert θ Sg) ≤
      (mvPowerSeriesNonconstCoeffsMul (Algebra.adjoin vk.integer (insert θ Sg)) (h ^ (N - 1)) σ).comap ((rescaleComp q (h ^ N)).restrictScalars vk.integer) := by
  set B := Algebra.adjoin vk.integer (insert θ Sg)
  set δ := (Polynomial.derivative g).eval θ
  intro a ha
  have h1 := adjoin_insert_root_le_comap_rescaleComp_derivative_sq q hq Sg hT θ g D.gP D.gθ D.derivative_eval_ne_zero ha
  have hhN : h ^ N = δ ^ 2 * (h ^ (N - 2) * h' ^ 2) := by
    rw [D.hh]
    have : N = (N - 2) + 2 := by omega
    rw [this, mul_pow, pow_add]; simp only [Nat.add_sub_cancel]; ring
  have ht' : h ^ (N - 2) * h' ^ 2 ∈ B := Subalgebra.mul_mem _ (Subalgebra.pow_mem _ D.mem_adjoin_insert _) (Subalgebra.pow_mem _ D.h'B _)
  show rescaleComp q (h ^ N) a ∈ mvPowerSeriesNonconstCoeffsMul B (h ^ (N - 1)) σ
  rw [hhN, rescaleComp_mul]
  have h2 := rescale_mem_mvPowerSeriesNonconstCoeffsMul ht' h1
  have h3 : δ * (h ^ (N - 2) * h' ^ 2) = h ^ (N - 1) * h' := by
    rw [D.hh]
    have : N - 1 = (N - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [h3] at h2
  exact mvPowerSeriesNonconstCoeffsMul_mul_le D.h'B h2

theorem C_inv_mul_mem_mvPowerSeriesNonconstCoeffsMul {M : Subalgebra vk.integer K} {c a : K} (hc : c ∈ M) (ha : a ≠ 0) {F : MvPowerSeries σ K}
    (hF : F ∈ mvPowerSeriesNonconstCoeffsMul M (c * a) σ) (h0 : constantCoeff F = a) :
    C a⁻¹ * F ∈ mvPowerSeriesNonconstCoeffsMul M c σ ∧ constantCoeff (C a⁻¹ * F) = 1 := by
  refine ⟨⟨fun d => ?_, fun d hd => ?_⟩, by rw [map_mul, constantCoeff_C, h0, inv_mul_cancel₀ ha]⟩
  · by_cases hd : d = 0
    · subst hd; rw [coeff_C_mul, coeff_zero_eq_constantCoeff_apply, h0, inv_mul_cancel₀ ha]
      exact Subalgebra.one_mem _
    · obtain ⟨b, hb, hbe⟩ := hF.2 d hd
      rw [coeff_C_mul, hbe]
      have : a⁻¹ * (c * a * b) = c * b := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ hc hb
  · obtain ⟨b, hb, hbe⟩ := hF.2 d hd
    rw [coeff_C_mul, hbe]
    exact ⟨b, hb, by field_simp⟩

theorem exists_rescaleComp_pow_eq_mul_C_add (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (Sg : Set K) (hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg))
    {θ : K} {g : Polynomial K} {h h' : K} (D : MonicRootData (vk := vk) Sg θ g h h') (N : ℕ) (hN : 2 ≤ N)
    (f : K) (m : ℕ) (hmN : m + 1 ≤ N) (hf : h ^ m * f ∈ Algebra.adjoin vk.integer (insert θ Sg)) :
    ∃ V ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (insert θ Sg)) σ,
      ∃ R ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (insert θ Sg)) σ, rescaleComp q (h ^ N) f = V * (C f + R) := by
  classical
  set B := Algebra.adjoin vk.integer (insert θ Sg)
  set φ := rescaleComp q (h ^ N)
  have hKB := adjoin_insert_root_le_comap_rescaleComp_pow q hq Sg hT D N hN
  have hh1 : φ h ∈ mvPowerSeriesNonconstCoeffsMul B (h ^ (N - 2) * h) σ := by
    have : h ^ (N - 2) * h = h ^ (N - 1) := by rw [← pow_succ]; congr 1; omega
    rw [this]; exact hKB D.mem_adjoin_insert
  obtain ⟨hU, hU1⟩ := C_inv_mul_mem_mvPowerSeriesNonconstCoeffsMul (Subalgebra.pow_mem _ D.mem_adjoin_insert _) D.h0 hh1 (constantCoeff_rescaleComp q hq _ h)
  set U := C h⁻¹ * φ h with hUdef
  obtain ⟨hUi, hUU⟩ := inv_mem_mvPowerSeriesNonconstCoeffsMul hU hU1
  set a := h ^ m * f with hadef
  have ha := hKB hf
  change φ a ∈ mvPowerSeriesNonconstCoeffsMul B (h ^ (N - 1)) σ at ha
  set R := C (h⁻¹ ^ m) * (φ a - C a) with hRdef
  have hR : R ∈ mvPowerSeriesCoeffsIn B σ := by
    intro d
    rw [hRdef, coeff_C_mul, map_sub]
    by_cases hd : d = 0
    · subst hd; rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_rescaleComp q hq,
        constantCoeff_C, sub_self, mul_zero]; exact Subalgebra.zero_mem _
    · rw [coeff_C, if_neg hd, sub_zero]
      obtain ⟨b, hb, hbe⟩ := ha.2 d hd
      rw [hbe]
      have : h⁻¹ ^ m * (h ^ (N - 1) * b) = h ^ (N - 1 - m) * b := by
        have e : h ^ (N - 1) = h ^ (N - 1 - m) * h ^ m := by rw [← pow_add]; congr 1; omega
        have hm0 : h ^ m ≠ 0 := pow_ne_zero _ D.h0
        rw [e, inv_pow]; field_simp
      rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ D.mem_adjoin_insert _) hb
  have hφh : φ h = C h * U := by
    rw [hUdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ D.h0, map_one, one_mul]
  have e1 : φ a = C h ^ m * U ^ m * φ f := by
    rw [hadef, map_mul, map_pow, hφh, mul_pow]
  have e2 : C f + R = U ^ m * φ f := by
    have hCf : (C f : MvPowerSeries σ K) = C (h⁻¹ ^ m) * C a := by
      rw [← map_mul, hadef, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ D.h0, one_pow, one_mul]
    rw [hRdef, hCf, ← mul_add, add_sub_cancel, e1, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_mul,
      ← mul_pow, inv_mul_cancel₀ D.h0, one_pow, map_one, one_mul]
  refine ⟨U⁻¹ ^ m, Subalgebra.pow_mem _ (mvPowerSeriesNonconstCoeffsMul_le_mvPowerSeriesCoeffsIn _ _ hUi) _, R, hR, ?_⟩
  rw [e2, ← mul_assoc, ← mul_pow, mul_comm U⁻¹ U, hUU, one_pow, one_mul]

theorem exists_pow_mul_mem_of_forall_exists (B : Subalgebra vk.integer K) {h : K} (hB : h ∈ B) (s : Finset K) (hs : ∀ z ∈ s, ∃ n, h ^ n * z ∈ B) :
    ∃ m, ∀ z ∈ s, h ^ m * z ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨m, hm⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
    obtain ⟨n, hn⟩ := hs j (Finset.mem_insert_self _ _)
    refine ⟨m + n, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rw [pow_add, mul_assoc]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hB _) hn
    · rw [pow_add, mul_comm (h ^ m), mul_assoc]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hB _) (hm z hz)

theorem rescaleComp_pow_mem_mvPowerSeriesCoeffsIn_adjoin (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (Sg : Set K) (hT : MapsCoeffsInto q (Algebra.adjoin vk.integer Sg))
    (s : Finset K) {θ g h h'} (D : MonicRootData (vk := vk) Sg θ g h h') (hθA : θ ∈ Algebra.adjoin vk.integer (s : Set K))
    (hxA : ∀ f ∈ Sg, f ∈ Algebra.adjoin vk.integer (s : Set K)) (m : ℕ)
    (hm : ∀ z ∈ s, h ^ m * z ∈ Algebra.adjoin vk.integer (insert θ Sg)) (N : ℕ) (hN : m + 2 ≤ N) :
    ∀ f ∈ Algebra.adjoin vk.integer (s : Set K), rescaleComp q (h ^ N) f ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (s : Set K)) σ := by
  classical
  have hBA : Algebra.adjoin vk.integer (insert θ Sg) ≤ Algebra.adjoin vk.integer (s : Set K) :=
    Algebra.adjoin_le (Set.insert_subset hθA (hxA))
  have : Algebra.adjoin vk.integer (s : Set K) ≤ (mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (s : Set K)) σ).comap ((rescaleComp q (h ^ N)).restrictScalars vk.integer) := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨V, hV, R, hR, hVR⟩ := exists_rescaleComp_pow_eq_mul_C_add q hq Sg hT D N (by omega) z m (by omega) (hm z hz)
    show rescaleComp q (h ^ N) z ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (s : Set K)) σ
    rw [hVR]
    exact Subalgebra.mul_mem _ (mvPowerSeriesCoeffsIn_mono hBA hV)
      (Subalgebra.add_mem _ (C_mem_mvPowerSeriesCoeffsIn (Algebra.subset_adjoin hz)) (mvPowerSeriesCoeffsIn_mono hBA hR))
  exact fun f hf => this hf

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
