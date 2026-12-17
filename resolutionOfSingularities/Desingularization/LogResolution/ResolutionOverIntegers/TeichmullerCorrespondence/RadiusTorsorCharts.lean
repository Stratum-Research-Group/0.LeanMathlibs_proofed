import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousAdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def torsorChart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
    {radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹, algebraMap K K' m₂ * T})

theorem radiusTorsorChart_eq_normalization_laurentAdjoin (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') :
    radiusTorsorChart A m₁ m₂ r T = normalization (LaurentAdjoin.laurentAdjoin A (radiusTorsorUnit m₁ m₂ r T)) := rfl

theorem fg_torsorChart {A : Subalgebra k K} (hA : A.FG) (m₁ m₂ : K) (r : ℕ) (T : K') : (torsorChart A m₁ m₂ r T).FG := by
  classical
  unfold torsorChart
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (hA.map _).sup ⟨{radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹, algebraMap K K' m₂ * T}, ?_⟩
  simp

theorem algebraMap_mul_pow_eq {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (hr : 0 < r) :
    (algebraMap K K' m₂ * T) ^ r = algebraMap K K' (m₂ ^ (r - 1) * m₁) * radiusTorsorUnit m₁ m₂ r T := by
  unfold radiusTorsorUnit
  rw [← mul_assoc, ← map_mul, mul_pow, ← map_pow]
  congr 2
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hr
  simp only [Nat.zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem isIntegral_algebraMap_mul {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (hr : 0 < r)
    (hm₁ : m₁ ∈ A) (hm₂ : m₂ ∈ A) :
    IsIntegral (LaurentAdjoin.laurentAdjoin A (radiusTorsorUnit m₁ m₂ r T)) (algebraMap K K' m₂ * T) := by
  have hc : algebraMap K K' (m₂ ^ (r - 1) * m₁) * radiusTorsorUnit m₁ m₂ r T ∈ LaurentAdjoin.laurentAdjoin A (radiusTorsorUnit m₁ m₂ r T) :=
    mul_mem (Algebra.subset_adjoin (Or.inl ⟨m₂ ^ (r - 1) * m₁, mul_mem (pow_mem hm₂ _) hm₁, rfl⟩))
      (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
  refine ⟨Polynomial.X ^ r - Polynomial.C ⟨_, hc⟩, Polynomial.monic_X_pow_sub_C _ hr.ne', ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, algebraMap_mul_pow_eq h₁ hr]
  exact sub_self _

theorem laurentAdjoin_le_torsorChart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') :
    LaurentAdjoin.laurentAdjoin A (radiusTorsorUnit m₁ m₂ r T) ≤ torsorChart A m₁ m₂ r T := by
  apply Algebra.adjoin_mono
  rintro x (hx | hx | hx)
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inl hx))

theorem torsorChart_le_radiusTorsorChart {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (hr : 0 < r) (hm₁ : m₁ ∈ A)
    (hm₂ : m₂ ∈ A) : torsorChart A m₁ m₂ r T ≤ radiusTorsorChart A m₁ m₂ r T := by
  apply Algebra.adjoin_le
  rintro x (hx | hx | hx | hx)
  · exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T hx
  · rw [hx]; exact (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1
  · rw [hx]; exact (RadiusTorsor.radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2
  · rw [Set.mem_singleton_iff.1 hx]
    exact Algebra.subset_adjoin (isIntegral_algebraMap_mul h₁ hr hm₁ hm₂)

theorem normalization_torsorChart {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (hr : 0 < r)
    (hm₁ : m₁ ∈ A) (hm₂ : m₂ ∈ A) : normalization (torsorChart A m₁ m₂ r T) = radiusTorsorChart A m₁ m₂ r T :=
  RadiusTorsor.normalization_eq_of_le_of_le_normalization (laurentAdjoin_le_torsorChart A m₁ m₂ r T) (torsorChart_le_radiusTorsorChart h₁ hr hm₁ hm₂)

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isFractionField_torsorChart {A : Subalgebra k K} (hA : IsFractionField A) {T : K'} (hTK : IntermediateField.adjoin K {T} = ⊤)
    {m₁ m₂ : K} {r : ℕ} (h₂ : m₂ ≠ 0) (hm₂ : m₂ ∈ A) : IsFractionField (torsorChart A m₁ m₂ r T) := by
  have hAC : mapToExtensionField (K' := K') A ≤ torsorChart A m₁ m₂ r T := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  let S : IntermediateField K K' :=
    { carrier := {x | ∃ a ∈ torsorChart A m₁ m₂ r T, ∃ b ∈ torsorChart A m₁ m₂ r T, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), b * d, mul_mem hb hd, mul_ne_zero hb0 hd0,
          by rw [div_add_div _ _ hb0 hd0]⟩
      algebraMap_mem' := by
        intro f
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA f
        exact ⟨algebraMap K K' a, hAC ⟨a, ha, rfl⟩, algebraMap K K' b, hAC ⟨b, hb, rfl⟩, (_root_.map_ne_zero _).2 hb0,
          by rw [map_div₀]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hm₂' : algebraMap K K' m₂ ≠ 0 := (_root_.map_ne_zero _).2 h₂
  have hTS : T ∈ S := ⟨algebraMap K K' m₂ * T, Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))),
    algebraMap K K' m₂, hAC ⟨m₂, hm₂, rfl⟩, hm₂', by field_simp⟩
  have hle : IntermediateField.adjoin K {T} ≤ S :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hTS)
  intro x
  exact hle (hTK ▸ IntermediateField.mem_top)

theorem isHomogeneous_mul {j : ℕ} {G : TorusGrading k K' j} {x y : K'} (hx : IsHomogeneous G x) (hy : IsHomogeneous G y) : IsHomogeneous G (x * y) := by
  obtain ⟨l, hl⟩ := hx; obtain ⟨l', hl'⟩ := hy; exact ⟨l + l', G.mul _ _ _ _ hl hl'⟩

theorem isHomogeneous_pow {j : ℕ} {G : TorusGrading k K' j} {x : K'} (hx : IsHomogeneous G x) (n : ℕ) : IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => exact ⟨0, by simpa using G.one⟩
  | succ n ih => rw [pow_succ]; exact isHomogeneous_mul ih hx

theorem isHomogeneous_inv {j : ℕ} {G : TorusGrading k K' j} {x : K'} (hx : IsHomogeneous G x) : IsHomogeneous G x⁻¹ := by
  obtain ⟨l, hl⟩ := hx; exact ⟨-l, G.inv _ _ hl⟩

theorem isHomogeneous_algebraMap {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)}
    (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) {f : K} (hf : IsHomogeneous G f) :
    IsHomogeneous G' (algebraMap K K' f) := by
  obtain ⟨l, hl⟩ := hf; exact ⟨_, hup _ _ hl⟩

theorem isHomogeneous_div {j : ℕ} {G : TorusGrading k K j} {f g : K} (hf : IsHomogeneous G f) (hg : IsHomogeneous G g) : IsHomogeneous G (f / g) := by
  obtain ⟨l, hl⟩ := hf; obtain ⟨l', hl'⟩ := hg
  rw [div_eq_mul_inv]; exact ⟨l + -l', G.mul _ _ _ _ hl (G.inv _ _ hl')⟩

variable [FaithfulSMul k K]

theorem isHomogeneous_mapToExtensionField (hgr : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)}
    (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) {A : Subalgebra k K} (hA : G.IsHomogeneous A) :
    G'.IsHomogeneous (mapToExtensionField A) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, c, hc, rfl⟩ := hgr.decomp hA ha
  rw [map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem (Fin.snoc l 0)
  refine Submodule.mem_inf.2 ⟨?_, ⟨c l, (hc l).2, rfl⟩⟩
  exact hup _ _ (hc l).1

theorem isNormalAffineChart_radiusTorsorChart (hnf : NormalizationFinite k) {A : Subalgebra k K} (hA : IsNormalAffineChart A) {m₁ m₂ : K} {r : ℕ} {T : K'}
    (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hr : 0 < r) (hm₁ : m₁ ∈ A) (hm₂ : m₂ ∈ A)
    (hTK : IntermediateField.adjoin K {T} = ⊤) : IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  rw [← normalization_torsorChart h₁ hr hm₁ hm₂]
  exact (hnf (fg_torsorChart hA.1 m₁ m₂ r T) (isFractionField_torsorChart hA.2.1 hTK h₂ hm₂)).1

theorem isHomogeneous_radiusTorsorChart (hgr : GradingProperties k) (hni : NormalizationInvariant k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)}
    (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) {T : K'} (hTd : T ∈ G'.pc (Fin.snoc 0 1))
    {A : Subalgebra k K} (hA : IsNormalAffineChart A) (hAi : G.IsHomogeneous A) {m₁ m₂ : K} {r : ℕ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (hd₁ : IsHomogeneous G m₁) (hd₂ : IsHomogeneous G m₂) (hr : 0 < r) (hm₁ : m₁ ∈ A) (hm₂ : m₂ ∈ A)
    (hTK : IntermediateField.adjoin K {T} = ⊤) : G'.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have hT : IsHomogeneous G' T := ⟨_, hTd⟩
  have hu : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T) := isHomogeneous_mul (isHomogeneous_algebraMap hup (isHomogeneous_div hd₂ hd₁)) (isHomogeneous_pow hT r)
  have hBi : G'.IsHomogeneous (torsorChart A m₁ m₂ r T) := hgr.adjoin (isHomogeneous_mapToExtensionField hgr hup hAi) (by
    rintro x (hx | hx | hx)
    · rw [hx]; exact hu
    · rw [hx]; exact isHomogeneous_inv hu
    · rw [Set.mem_singleton_iff.1 hx]; exact isHomogeneous_mul (isHomogeneous_algebraMap hup hd₂) hT)
  rw [← normalization_torsorChart h₁ hr hm₁ hm₂]
  exact hni hBi (fg_torsorChart hA.1 m₁ m₂ r T) (isFractionField_torsorChart hA.2.1 hTK h₂ hm₂)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
