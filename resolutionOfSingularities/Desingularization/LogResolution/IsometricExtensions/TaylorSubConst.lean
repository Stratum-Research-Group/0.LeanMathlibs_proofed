import Desingularization.LogResolution.IsometricExtensions.LinearTaylorSubPderiv
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity

section
variable {j : ℕ} {E : Type u} [NormedField E]

lemma hasOrderAtLeast_zero (n : ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (0 : MvPowerSeries (Fin j) E) := fun _ _ => by simp

lemma hasOrderAtLeast_sum {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries (Fin j) E) (n : ℕ)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (f i)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasOrderAtLeast_one_iff_constantCoeff_eq_zero (g : MvPowerSeries (Fin j) E) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g ↔ constantCoeff g = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h J hJ
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_forall_hasOrderAtLeast (g : MvPowerSeries (Fin j) E) (h : ∀ n, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) : g = 0 := by
  ext J; exact h (J.degree + 1) J (Nat.lt_succ_self _)

lemma norm_sum_le_of_forall_norm_le [IsUltrametricDist E] {ι : Type} (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def coordMonomial (I : Fin j → Fin p) : G.O := ∏ m, G.u m ^ (I m : ℕ)

lemma exists_eq_sum_coordMonomial_mul_pow [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] (g : G.O) :
    ∃ ao : (Fin j → Fin p) → G.O,
    (∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (ao I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ g = ∑ I, coordMonomial G I * ao I ^ p := by
  classical
  obtain ⟨a, ha, hdec⟩ := exists_eq_sum_monomialX_mul_pow (p := p) (hasBoundedCoeffs_of_mem_boundedSubalgebra G g)
  refine ⟨fun I => ⟨a I, mem_boundedSubalgebra_of_hasBoundedCoeffs G (ha I).1⟩, fun I => (ha I).2, ?_⟩
  apply Subtype.ext
  simp only [coordMonomial, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finsetProd, G.u_eq]
  exact hdec

lemma apply_coordMonomial_eq_of_apply_coordinate_eq {R : Type*} [CommRing R] (φ₁ φ₂ : G.O →+* R) (h : ∀ m, φ₁ (G.u m) = φ₂ (G.u m))
    (I : Fin j → Fin p) : φ₁ (coordMonomial G I) = φ₂ (coordMonomial G I) := by
  simp [coordMonomial, map_prod, map_pow, h]

variable {ρ : ℝ} {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

noncomputable def compRingHom (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : G.O →+* G.O where
  toFun g := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g, mem_boundedSubalgebra_of_hasBoundedCoeffs G (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hδ hρ0 hρ1.le (hasBoundedCoeffs_of_mem_boundedSubalgebra G g))⟩
  map_one' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one δ)
  map_mul' g h := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hδ hρ0 hρ1 (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) (hasBoundedCoeffs_of_mem_boundedSubalgebra G h))
  map_zero' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero δ)
  map_add' g h := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hδ hρ0 hρ1 (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) (hasBoundedCoeffs_of_mem_boundedSubalgebra G h))

lemma hasBoundedCoeffs_taylor (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor x) := ⟨‖x‖, G.norm_coeff_taylor_le x⟩

noncomputable def taylorBounded : G.O →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) G.E :=
  (G.taylor.comp G.ψ).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) G.E) fun g => hasBoundedCoeffs_taylor G (G.ψ g)

noncomputable def taylorSubConst (hδb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  fun m => G.taylor (toGaussField G (δ m) (hδb m)) - C (G.ψ (G.u m))

lemma isAdmissibleSubst_taylorSubConst (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hd : ∀ m, CoeffClose ρ (δ m) (X m)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (taylorSubConst G hδ.hasBoundedCoeffs) := by
  intro m
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 (hd m)
  have hsub : G.ψ (G.u m) = toGaussField G (X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) := (toGaussField_X G m).symm
  have hc : toGaussField G (δ m) (hδ.hasBoundedCoeffs m) - G.ψ (G.u m) = toGaussField G (δ m - X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) := by
    rw [hsub, toGaussField_sub]
  constructor
  · intro I
    simp only [taylorSubConst]
    rw [map_sub, coeff_C]
    split_ifs with hI
    · subst hI
      rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, hc, norm_toGaussField]; exact hs.trans hρ1.le
    · rw [sub_zero]
      exact (G.norm_coeff_taylor_le _ I).trans (by rw [norm_toGaussField]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m).1)
  · simp only [taylorSubConst]
    rw [map_sub, constantCoeff_C, G.constantCoeff_taylor, hc, norm_toGaussField]; exact hs

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  {ρ : ℝ} {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma hasIntegralCoeffs_coordMonomial (I : Fin j → Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coordMonomial G I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  simp only [coordMonomial, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, G.u_eq]
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasIntegralCoeffs_one
  | insert m s hm ih => rw [Finset.prod_insert hm]; exact hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hasIntegralCoeffs_X m) _) ih

theorem comp_taylorSubConst_taylor_toGaussField (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ) (hd : ∀ m, CoeffClose ρ (δ m) (X m))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorSubConst G hδ.hasBoundedCoeffs) (G.taylor (toGaussField G f hf)) =
      G.taylor (toGaussField G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hδ hρ0 hρ1.le hf)) := by
  classical
  have hA := isAdmissibleSubst_taylorSubConst G hρ0 hρ1 hδ hd
  have hchar := charP_field G
  let A : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hA hρ0 hρ1).toRingHom.comp (taylorBounded G)
  let B : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := (G.taylor.comp G.ψ).comp (compRingHom G hδ hρ0 hρ1)
  have hAa : ∀ g : G.O, A g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorSubConst G hδ.hasBoundedCoeffs) (G.taylor (G.ψ g)) := fun g => rfl
  have hBa : ∀ g : G.O, B g = G.taylor (G.ψ (compRingHom G hδ hρ0 hρ1 g)) := fun g => rfl
  have hcmpO : ∀ g : G.O, ((compRingHom G hδ hρ0 hρ1 g : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g := fun g => rfl
  have hu : ∀ m, A (G.u m) = B (G.u m) := by
    intro m
    rw [hAa, hBa, G.taylor_coordinate, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    have : compRingHom G hδ hρ0 hρ1 (G.u m) = ⟨δ m, mem_boundedSubalgebra_of_hasBoundedCoeffs G (hδ.hasBoundedCoeffs m)⟩ := by
      apply Subtype.ext; rw [hcmpO, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    rw [this]; simp only [taylorSubConst]; rw [add_sub_cancel]; rfl
  let H₁ : G.O →+* G.E := (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E →+* G.E).comp A
  let H₂ : G.O →+* G.E := (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E →+* G.E).comp B
  have hH : ∀ m, H₁ (G.u m) = H₂ (G.u m) := fun m => by
    simp only [H₁, H₂, RingHom.comp_apply, hu m]
  have hz : ∀ m, ‖constantCoeff (taylorSubConst G hδ.hasBoundedCoeffs m)‖ ≤ ρ := fun m => (hA m).2
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => constantCoeff (taylorSubConst G hδ.hasBoundedCoeffs m)) := fun m => (hz m).trans_lt hρ1
  have hB1 : ∀ g : G.O, H₂ g = G.ψ (compRingHom G hδ hρ0 hρ1 g) := fun g => G.constantCoeff_taylor _
  have hA1 : ∀ g : G.O, H₁ g = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (taylorSubConst G hδ.hasBoundedCoeffs m)) (G.taylor (G.ψ g)) :=
    fun g => constantCoeff_comp hA hρ0 hρ1 (hasBoundedCoeffs_taylor G _)
  have b0 : ∀ g : G.O, ‖H₁ g - H₂ g‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro g
    have e1 : ‖H₁ g - G.ψ g‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      rw [hA1]
      have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖G.ψ g‖ 1 (G.taylor (G.ψ g) - C (G.ψ g)) := by
        intro J
        rw [map_sub, coeff_C]
        split_ifs with hJ
        · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]; positivity
        · rw [sub_zero]
          have : 1 - J.degree = 0 := by
            have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
            omega
          rw [this, pow_zero, mul_one]; exact G.norm_coeff_taylor_le _ J
      have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hz (norm_nonneg _) hfil
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (hasBoundedCoeffs_taylor G _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, pow_one, G.iso] at h1
      rw [mul_comm]; exact h1
    have e2 : ‖G.ψ g - H₂ g‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      rw [hB1, ← map_sub, G.iso]
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun J => ?_
      have := norm_coeff_comp_sub_self_le hρ0 hρ1 hδ hd (hasBoundedCoeffs_of_mem_boundedSubalgebra G g) J
      show ‖coeff J ((g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ g)‖ ≤ _
      rw [← neg_sub, map_neg, norm_neg]; exact this
    calc ‖H₁ g - H₂ g‖ = ‖(H₁ g - G.ψ g) + (G.ψ g - H₂ g)‖ := by ring_nf
      _ ≤ max ‖H₁ g - G.ψ g‖ ‖G.ψ g - H₂ g‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le e1 e2
  have bN : ∀ N (g : G.O), ‖H₁ g - H₂ g‖ ≤ ρ ^ (p ^ N) * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro N
    induction N with
    | zero => intro g; rw [pow_zero, pow_one]; exact b0 g
    | succ N ih =>
      intro g
      obtain ⟨ao, hao, hg⟩ := exists_eq_sum_coordMonomial_mul_pow G g
      have hx : ∀ I, H₁ (coordMonomial G I) = H₂ (coordMonomial G I) := apply_coordMonomial_eq_of_apply_coordinate_eq G H₁ H₂ hH
      have hsum : H₁ g - H₂ g = ∑ I, H₂ (coordMonomial G I) * (H₁ (ao I) - H₂ (ao I)) ^ p := by
        rw [hg, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hx, sub_pow_char, mul_sub]
      rw [hsum]
      refine norm_sum_le_of_forall_norm_le _ _ (mul_nonneg (pow_nonneg hρ0 _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun I _ => ?_
      rw [norm_mul, norm_pow]
      have hxn : ‖H₂ (coordMonomial G I)‖ ≤ 1 := by
        rw [hB1, G.iso, hcmpO]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hδ hρ0 hρ1.le (hasBoundedCoeffs_of_mem_boundedSubalgebra G _)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hasIntegralCoeffs_coordMonomial G I))
      have hi := ih (ao I)
      calc ‖H₂ (coordMonomial G I)‖ * ‖H₁ (ao I) - H₂ (ao I)‖ ^ p
          ≤ 1 * (ρ ^ (p ^ N) * Desingularization.NonarchimedeanAnalysis.supNorm (ao I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ^ p :=
            mul_le_mul hxn (pow_le_pow_left₀ (norm_nonneg _) hi p) (by positivity) zero_le_one
        _ = ρ ^ (p ^ (N + 1)) * Desingularization.NonarchimedeanAnalysis.supNorm (ao I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p := by rw [one_mul, mul_pow, ← pow_mul, pow_succ]
        _ ≤ ρ ^ (p ^ (N + 1)) * Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
            mul_le_mul_of_nonneg_left (hao I) (pow_nonneg hρ0 _)
  have h0 : ∀ g : G.O, H₁ g = H₂ g := by
    intro g
    refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hρ0 hρ1 (A := Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) fun N => ?_)
    refine (bN N g).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self hp.out.one_lt).le) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  letI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) p :=
    charP_of_injective_algebraMap (algebraMap G.E (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)).injective p
  have sN : ∀ N (g : G.O), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ N) (A g - B g) := by
    intro N
    induction N with
    | zero =>
      intro g; rw [pow_zero, hasOrderAtLeast_one_iff_constantCoeff_eq_zero, map_sub]; exact sub_eq_zero.2 (h0 g)
    | succ N ih =>
      intro g
      obtain ⟨ao, -, hg⟩ := exists_eq_sum_coordMonomial_mul_pow G g
      have hx : ∀ I, A (coordMonomial G I) = B (coordMonomial G I) := apply_coordMonomial_eq_of_apply_coordinate_eq G A B hu
      have hsum : A g - B g = ∑ I, B (coordMonomial G I) * (A (ao I) - B (ao I)) ^ p := by
        rw [hg, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hx, sub_pow_char, mul_sub]
      rw [hsum]
      refine hasOrderAtLeast_sum _ _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left ?_ _
      rw [pow_succ]; exact (ih (ao I)).pow p
  have key := eq_zero_of_forall_hasOrderAtLeast _ fun n J hJ =>
    sN n ⟨f, mem_boundedSubalgebra_of_hasBoundedCoeffs G hf⟩ J (lt_of_lt_of_le hJ (Nat.lt_pow_self hp.out.one_lt).le)
  exact sub_eq_zero.1 key

end
end Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity
