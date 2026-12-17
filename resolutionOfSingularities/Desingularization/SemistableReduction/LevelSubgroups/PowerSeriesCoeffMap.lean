import Desingularization.SemistableReduction.LevelSubgroups.BinomialTruncatedTaylorSum
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {σ : Type*} {R : Type*} [CommRing R]

noncomputable def powerSeriesCoeffMap (n : ℕ) : MvPolynomial σ (PowerSeries R) →+ MvPolynomial σ R where
  toFun Q := (AddMonoidAlgebra.map (PowerSeries.coeff n).toAddMonoidHom Q : MvPolynomial σ R)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[simp] lemma coeff_powerSeriesCoeffMap (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) (β : σ →₀ ℕ) :
    (powerSeriesCoeffMap n Q).coeff β = PowerSeries.coeff n (Q.coeff β) := coeff_addMonoidAlgebraMap _ _ _

lemma powerSeriesCoeffMap_mul_map_C (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) (G : MvPolynomial σ R) :
    powerSeriesCoeffMap n (Q * map PowerSeries.C G) = powerSeriesCoeffMap n Q * G := by
  classical
  ext β
  rw [coeff_powerSeriesCoeffMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, PowerSeries.coeff_mul_C, coeff_powerSeriesCoeffMap]

lemma powerSeriesCoeffMap_C (n : ℕ) (t : PowerSeries R) : powerSeriesCoeffMap n (C t : MvPolynomial σ (PowerSeries R)) = C (PowerSeries.coeff n t) := by
  classical
  ext β
  rw [coeff_powerSeriesCoeffMap, coeff_C, coeff_C]
  split_ifs <;> simp

lemma powerSeriesCoeffMap_C_mul_map_C (n : ℕ) (t : PowerSeries R) (G : MvPolynomial σ R) :
    powerSeriesCoeffMap n (C t * map PowerSeries.C G) = C (PowerSeries.coeff n t) * G := by
  rw [powerSeriesCoeffMap_mul_map_C, powerSeriesCoeffMap_C]

lemma powerSeriesCoeffMap_map_C (n : ℕ) (G : MvPolynomial σ R) :
    powerSeriesCoeffMap n (map PowerSeries.C G) = if n = 0 then G else 0 := by
  have := powerSeriesCoeffMap_C_mul_map_C (σ := σ) n 1 G
  rw [map_one, one_mul] at this
  rw [this, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma powerSeriesCoeffMap_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) :
    powerSeriesCoeffMap n (map (PowerSeries.map f) Q) = map f (powerSeriesCoeffMap n Q) := by
  ext β
  rw [coeff_powerSeriesCoeffMap, coeff_map, coeff_map, coeff_powerSeriesCoeffMap, PowerSeries.coeff_map]

lemma powerSeriesCoeffMap_mem_of_mem_map (I : Ideal (MvPolynomial σ R)) (n : ℕ) {Q : MvPolynomial σ (PowerSeries R)}
    (hQ : Q ∈ I.map (map PowerSeries.C)) : powerSeriesCoeffMap n Q ∈ I := by
  have key : ∀ a, powerSeriesCoeffMap n (a * Q) ∈ I := by
    refine Submodule.span_induction (p := fun x _ => ∀ a, powerSeriesCoeffMap n (a * x) ∈ I) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨G, hG, rfl⟩ a
      rw [powerSeriesCoeffMap_mul_map_C]; exact I.mul_mem_left _ hG
    · intro a; rw [mul_zero, map_zero]; exact I.zero_mem
    · intro x y _ _ hx hy a; rw [mul_add, map_add]; exact I.add_mem (hx a) (hy a)
    · intro b x _ hx a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using key 1

end

section
variable {σ : Type*} {κ : Type u} [Field κ]

lemma mem_span_of_powerSeriesCoeffMap_mem (V : Submodule κ (MvPolynomial σ κ)) (Q : MvPolynomial σ (PowerSeries κ))
    (hQ : ∀ n, powerSeriesCoeffMap n Q ∈ V) :
    Q ∈ Submodule.span (PowerSeries κ) (map PowerSeries.C '' (V : Set (MvPolynomial σ κ))) := by
  classical
  set S : Set (σ →₀ ℕ) := ↑Q.support
  set W : Submodule κ (MvPolynomial σ κ) := V ⊓ restrictSupport κ S
  have : FiniteDimensional κ (restrictSupport κ S) :=
    Module.Finite.of_basis (basisRestrictSupport κ S)
  have : FiniteDimensional κ W := Submodule.finiteDimensional_of_le inf_le_right
  have hW : ∀ n, powerSeriesCoeffMap n Q ∈ W := by
    intro n
    refine ⟨hQ n, ?_⟩
    show powerSeriesCoeffMap n Q ∈ restrictSupport κ S
    rw [mem_restrictSupport_iff]
    intro β hβ
    rw [Finset.mem_coe, mem_support_iff, coeff_powerSeriesCoeffMap] at hβ
    rw [Finset.mem_coe, mem_support_iff]
    intro h0; rw [h0, map_zero] at hβ; exact hβ rfl
  let b := Module.finBasis κ W
  let lam : ℕ → Fin (Module.finrank κ W) → κ := fun n i => b.repr ⟨powerSeriesCoeffMap n Q, hW n⟩ i
  let f : Fin (Module.finrank κ W) → PowerSeries κ := fun i => PowerSeries.mk fun n => lam n i
  have hQe : Q = ∑ i, f i • map PowerSeries.C ((b i : W) : MvPolynomial σ κ) := by
    ext β n
    have h1 := congrArg (fun w : W => ((w : MvPolynomial σ κ).coeff β)) (b.sum_repr ⟨powerSeriesCoeffMap n Q, hW n⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h1
    rw [← coeff_powerSeriesCoeffMap, ← h1, coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_map, smul_eq_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
  rw [hQe]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨_, (b i).2.1, rfl⟩

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
