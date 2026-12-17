import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.OrthonormalMonomials
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

theorem residue_sum_of_norm_le_one {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {ι' : Type*} (s : Finset ι')
    (f : ι' → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self a s))
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
          fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

noncomputable abbrev adjoinPoints (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) : Subalgebra L.K' E.Q :=
  Algebra.adjoin L.K' (Set.range fun g : M => L.η g)

theorem memPointSpan_of_mem_adjoinPoints {x : E.Q} (hx : x ∈ adjoinPoints L M) : MemPointSpan L M x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact MemPointSpan.point g
  | algebraMap c => exact MemPointSpan.of_mem_baseField c.2
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem isIntegral_adjoinPoints_of_mem_subtowerField {a : E.Q} (ha : a ∈ L.Kj) : IsIntegral (adjoinPoints L M) a := by
  obtain ⟨f, hf, hfK, hfa⟩ := isAlgebraic_over_baseField_of_mem_subtowerField a ha
  obtain ⟨f₀, hf₀⟩ : f ∈ lifts (algebraMap L.K' E.Q) :=
    (lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, hfK i⟩, rfl⟩
  have halg : IsAlgebraic L.K' a := by
    refine ⟨f₀, fun h0 => hf ?_, ?_⟩
    · rw [← hf₀]; simp [h0]
    · rw [aeval_def, eval₂_eq_eval_map]
      have : f₀.map (algebraMap L.K' E.Q) = f := hf₀
      rw [this, hfa]
  exact (isAlgebraic_iff_isIntegral.1 halg).tower_top

theorem isIntegral_adjoinPoints_sum_mul_point {r : ℕ} (A : Fin r → E.Q) (hA : ∀ l, A l ∈ L.Kj) (g : Fin r → M) :
    IsIntegral (adjoinPoints L M) (∑ l, A l * L.η (g l)) :=
  IsIntegral.sum _ fun l _ => (isIntegral_adjoinPoints_of_mem_subtowerField (hA l)).mul
    (by
      have : L.η (g l) = algebraMap (adjoinPoints L M) E.Q ⟨L.η (g l), Algebra.subset_adjoin ⟨g l, rfl⟩⟩ := rfl
      rw [this]; exact isIntegral_algebraMap)

theorem isAlgebraic_residue_of_isIntegral (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} {y : Fin s → E.Q}
    (hW : ∀ z, MemPointSpan L M z → ‖z‖ ≤ 1 →
      IsAlgebraic (Algebra.adjoin (residueBaseField L) (Set.range fun l => residue (y l))) (residue z))
    {v : E.Q} (hint : IsIntegral (adjoinPoints L M) v) (hv1 : ‖v‖ ≤ 1) :
    IsAlgebraic (Algebra.adjoin (residueBaseField L) (Set.range fun l => residue (y l))) (residue v) := by
  classical
  obtain ⟨f, hmon, hf⟩ := hint
  set d := f.natDegree
  let w : Fin (d + 1) → E.Q := fun i => (f.coeff i : E.Q)
  have hne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := Finset.univ_nonempty
  set μ := Finset.univ.sup' hne (fun i => ‖w i‖) with hμ
  have hwd : ‖w (Fin.last d)‖ = 1 := by
    simp only [w, Fin.val_last]; rw [hmon.coeff_natDegree]; simp
  have hμ1 : 1 ≤ μ := hwd ▸ Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ _)
  obtain ⟨c, hcK, hc⟩ := hv μ (by linarith)
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hc; linarith
  let u : Fin (d + 1) → E.Q := fun i => c⁻¹ * w i
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    simp only [u, norm_mul, norm_inv, hc]
    rw [inv_mul_le_iff₀ (by linarith)]; simpa using Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ i)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖w i‖)
  have hu0 : ‖u i0‖ = 1 := by
    simp only [u, norm_mul, norm_inv, hc, ← hi0, ← hμ]; field_simp
  have huW : ∀ i, MemPointSpan L M (u i) := fun i => MemPointSpan.const_mul (L.K'.inv_mem hcK) (memPointSpan_of_mem_adjoinPoints (f.coeff i).2)
  have hsum : ∑ i : Fin (d + 1), u i * v ^ (i : ℕ) = 0 := by
    have h1 : ∑ i : Fin (d + 1), w i * v ^ (i : ℕ) = 0 := by
      rw [← hf, eval₂_eq_sum_range, Finset.sum_range (fun i => algebraMap (adjoinPoints L M) E.Q (f.coeff i) * v ^ i)]
      rfl
    simp only [u, mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  have hres : ∑ i : Fin (d + 1), residue (u i) * residue v ^ (i : ℕ) = 0 := by
    have hn : ∀ i, ‖u i * v ^ (i : ℕ)‖ ≤ 1 := fun i => by
      rw [norm_mul, norm_pow]; exact mul_le_one₀ (hu1 i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hv1)
    rw [← residue_zero, ← hsum, residue_sum_of_norm_le_one _ _ fun i _ => hn i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hu1 i) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1), residue_pow hv1]
  set s' : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := Set.range (fun l => residue (y l)) ∪ Set.range (fun i => residue (u i))
  have hmem : ∀ i, residue (u i) ∈ Algebra.adjoin (residueBaseField L) s' := fun i =>
    Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  let Pa : (Algebra.adjoin (residueBaseField L) s')[X] := ∑ i : Fin (d + 1), C ⟨residue (u i), hmem i⟩ * X ^ (i : ℕ)
  have hPa : Pa ≠ 0 := by
    intro h0
    have := congrArg (fun f => Polynomial.coeff f (i0 : ℕ)) h0
    simp only [Pa, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun k _ hk => if_neg (fun h => hk (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    have h2 : residue (u i0) = 0 := congrArg Subtype.val this
    rw [residue_eq_zero_iff_norm_lt_one (hu1 i0), hu0] at h2
    exact lt_irrefl _ h2
  have halg : IsAlgebraic (Algebra.adjoin (residueBaseField L) s') (residue v) := by
    refine ⟨Pa, hPa, ?_⟩
    simp only [Pa, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    exact hres
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun x hx => ?_) halg
  rcases hx.1 with ⟨l, rfl⟩ | ⟨i, rfl⟩
  · exact absurd ⟨l, rfl⟩ hx.2
  · exact hW _ (huW i) (hu1 i)
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
