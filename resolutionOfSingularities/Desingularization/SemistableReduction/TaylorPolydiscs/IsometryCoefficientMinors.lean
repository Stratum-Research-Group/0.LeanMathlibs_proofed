import Desingularization.SemistableReduction.TaylorPolydiscs.CoefficientMinors
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {σ : Type}

lemma coeffMinor_map {d : ℕ} (i : P →+* Q) (w : Fin d → MvPowerSeries σ P) (I : Fin d → (σ →₀ ℕ)) :
    coeffMinor (fun b => map i (w b)) I = (coeffMinor w I).map i := by
  ext a b; simp [coeffMinor, coeff_map]

theorem exists_norm_le_norm_coeff_sum_smul_map {d : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (y : Fin d → MvPowerSeries σ P)
    (hy1 : ∀ b J, ‖coeff J (y b)‖ ≤ 1)
    (hy : ∀ (c : Fin d → P) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • y b')‖)
    (c : Fin d → Q) (b : Fin d) : ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • map i (y b'))‖ := by
  obtain ⟨I, hI⟩ := exists_norm_det_coeffMinor_eq_one d y hy1 hy
  have hdet : ‖(coeffMinor (fun b => map i (y b)) I).det‖ = 1 := by
    rw [coeffMinor_map]
    have h2 := RingHom.map_det i (coeffMinor y I)
    rw [show (coeffMinor y I).map i = i.mapMatrix (coeffMinor y I) from rfl, ← h2, hi, hI]
  obtain ⟨a, ha⟩ := exists_norm_le_norm_coeff_of_norm_det_coeffMinor_eq_one (fun b => map i (y b)) I
    (fun a b => by rw [coeff_map, hi]; exact hy1 _ _) hdet c b
  exact ⟨I a, ha⟩

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {m : ℕ}

theorem reductionsAlgIndependent_map_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {x : Fin m → MvPowerSeries (Fin m) P}
    (hx : ReductionsAlgIndependent x) : ReductionsAlgIndependent (fun a => map i (x a)) := by
  classical
  refine ⟨fun a I => by rw [coeff_map, hi]; exact hx.1 a I, fun G' I => ?_⟩
  by_cases hI : I ∈ G'.support
  swap
  · refine ⟨0, ?_⟩
    have : G'.coeff I = 0 := by simpa [MvPolynomial.mem_support_iff] using hI
    rw [this, norm_zero]; exact norm_nonneg _
  set s := G'.support
  set e := s.equivFin
  set K : Fin s.card → (Fin m →₀ ℕ) := fun b => (e.symm b : Fin m →₀ ℕ) with hK
  have hKinj : Function.Injective K := fun b b' h => e.symm.injective (Subtype.ext h)
  set w : Fin s.card → MvPowerSeries (Fin m) P := fun b => (K b).prod fun a k => x a ^ k with hw
  have hw1 : ∀ b J, ‖coeff J (w b)‖ ≤ 1 := by
    intro b J
    refine coeffNormLe_prod _ _ (fun a _ => ?_) J
    exact CoeffNormLe.pow (hx.1 a) _
  have haev : ∀ (R : Type u) [NormedField R] (x' : Fin m → MvPowerSeries (Fin m) R)
      (c : Fin s.card → R), MvPolynomial.aeval x' (∑ b, MvPolynomial.monomial (K b) (c b)) =
        ∑ b, c b • (K b).prod fun a k => x' a ^ k := by
    intro R _ x' c
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
  have hcoef : ∀ (R : Type u) [NormedField R] (c : Fin s.card → R) (b : Fin s.card),
      (∑ b', MvPolynomial.monomial (K b') (c b')).coeff (K b) = c b := by
    intro R _ c b
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb' (hKinj h))]
    · simp
  have hy : ∀ (c : Fin s.card → P) (b : Fin s.card), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w b')‖ := by
    intro c b
    obtain ⟨J, hJ⟩ := hx.2 (∑ b', MvPolynomial.monomial (K b') (c b')) (K b)
    rw [hcoef, haev] at hJ
    exact ⟨J, hJ⟩
  set b0 := e ⟨I, hI⟩
  have hKb0 : K b0 = I := by simp [K, b0]
  obtain ⟨J, hJ⟩ := exists_norm_le_norm_coeff_sum_smul_map i hi w hw1 hy (fun b => G'.coeff (K b)) b0
  refine ⟨J, ?_⟩
  have hG' : G' = ∑ b, MvPolynomial.monomial (K b) (G'.coeff (K b)) := by
    conv_lhs => rw [MvPolynomial.as_sum G']
    rw [← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp e.symm (fun t : s => MvPolynomial.monomial (t : Fin m →₀ ℕ)
      (G'.coeff t))).symm
  rw [hKb0] at hJ
  have hae : MvPolynomial.aeval (fun a => map i (x a)) G' =
      ∑ b, G'.coeff (K b) • map i (w b) := by
    conv_lhs => rw [hG']
    rw [haev]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [w]
    rw [map_finsuppProd]
    simp [map_pow]
  rw [hae]; exact hJ

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
