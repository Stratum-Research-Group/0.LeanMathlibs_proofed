import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace RestrictedPowerSeriesFiniteSupport

def HasFiniteSupport {n : ℕ} (g : MvPowerSeries (Fin n) (WittVector p O)) : Prop := {I | coeff I g ≠ 0}.Finite

def totalDegree {n : ℕ} (I : Fin n →₀ ℕ) : ℕ := I.sum fun _ k => k

theorem coeff_algebraMap_mul {n : ℕ} (x : WittVector p O) (g : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    coeff I (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x * g) =
      x * coeff I g := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C_mul]

theorem coeff_mul_notMem_subset_add_of_notMem_of_ne_zero {n : ℕ} (J : Ideal (WittVector p O)) (f g : MvPowerSeries (Fin n) (WittVector p O)) :
    {I | coeff I (f * g) ∉ J} ⊆
      Set.image2 (· + ·) {I | coeff I f ∉ J} {I | coeff I g ≠ 0} := by
  classical
  intro I hI
  simp only [Set.mem_setOf_eq] at hI
  rw [coeff_mul] at hI
  by_contra hcon
  apply hI
  refine J.sum_mem fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : coeff x.1 f ∈ J
  · exact J.mul_mem_right _ h1
  · by_cases h2 : coeff x.2 g = 0
    · rw [h2, mul_zero]; exact J.zero_mem
    · exact (hcon ⟨x.1, h1, x.2, h2, hx⟩).elim

theorem hasFiniteSupport_add {n : ℕ} {f g : MvPowerSeries (Fin n) (WittVector p O)} (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    HasFiniteSupport (f + g) := by
  refine (hf.union hg).subset fun I hI => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
  exact hI (by rw [map_add, hc.1, hc.2, add_zero])

theorem hasFiniteSupport_algebraMap_mul {n : ℕ} (x : WittVector p O) {g : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : HasFiniteSupport g) :
    HasFiniteSupport (algebraMap (WittVector p O) _ x * g) := by
  refine hg.subset fun I hI => ?_
  intro h0
  exact hI (by rw [coeff_algebraMap_mul, h0, mul_zero])

theorem hasFiniteSupport_mul {n : ℕ} {f g : MvPowerSeries (Fin n) (WittVector p O)} (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    HasFiniteSupport (f * g) := by
  refine ((hf.image2 (· + ·) hg)).subset ?_
  intro I hI
  have := coeff_mul_notMem_subset_add_of_notMem_of_ne_zero (⊥ : Ideal (WittVector p O)) f g
    (show coeff I (f * g) ∉ (⊥ : Ideal (WittVector p O)) by
      rw [Ideal.mem_bot]; exact hI)
  obtain ⟨i, hi, j, hj, hij⟩ := this
  exact ⟨i, by simpa [Ideal.mem_bot] using hi, j, hj, hij⟩

theorem isRestricted_of_hasFiniteSupport (V : PerfectCompleteValuation p O) {n : ℕ} {g : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : HasFiniteSupport g) :
    IsRestricted V g := by
  intro ϖ _ _ m
  refine hg.subset fun I hI => ?_
  intro h0
  exact hI (by rw [h0]; exact Ideal.zero_mem _)

theorem isRestricted_add (V : PerfectCompleteValuation p O) {n : ℕ} {f g : MvPowerSeries (Fin n) (WittVector p O)}
    (hf : IsRestricted V f)
    (hg : IsRestricted V g) : IsRestricted V (f + g) := by
  intro ϖ h0 h1 m
  refine ((hf ϖ h0 h1 m).union (hg ϖ h0 h1 m)).subset fun I hI => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
  exact hI (by rw [map_add]; exact Ideal.add_mem _ hc.1 hc.2)

theorem isRestricted_algebraMap_mul (V : PerfectCompleteValuation p O) {n : ℕ} (x : WittVector p O)
    {g : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : IsRestricted V g) : IsRestricted V (algebraMap (WittVector p O) _ x * g) := by
  intro ϖ h0 h1 m
  refine (hg ϖ h0 h1 m).subset fun I hI => ?_
  intro hm
  exact hI (by rw [coeff_algebraMap_mul]; exact Ideal.mul_mem_left _ _ hm)

theorem isRestricted_mul_of_hasFiniteSupport (V : PerfectCompleteValuation p O) {n : ℕ} {f g : MvPowerSeries (Fin n) (WittVector p O)}
    (hf : IsRestricted V f) (hg : HasFiniteSupport g) : IsRestricted V (f * g) := by
  intro ϖ h0 h1 m
  exact ((hf ϖ h0 h1 m).image2 (· + ·) hg).subset (coeff_mul_notMem_subset_add_of_notMem_of_ne_zero _ f g)

theorem le_totalDegree {n : ℕ} (I : Fin n →₀ ℕ) (i : Fin n) : I i ≤ totalDegree I := by
  unfold totalDegree Finsupp.sum
  by_cases hi : i ∈ I.support
  · exact Finset.single_le_sum (f := fun j => I j) (fun j _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

theorem finite_totalDegree_lt {n : ℕ} (B : ℕ) : {I : Fin n →₀ ℕ | totalDegree I < B}.Finite := by
  refine (Set.finite_range
    (fun f : Fin n → Fin B => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ)))).subset ?_
  intro I hI
  exact ⟨fun i => ⟨I i, lt_of_le_of_lt (le_totalDegree I i) hI⟩, by ext i; simp⟩

theorem coeff_rescaleByTeichmuller {n : ℕ} (ρ : O) (F : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    coeff I (rescaleByTeichmuller ρ F) = WittVector.teichmuller p ρ ^ totalDegree I * coeff I F := by
  rw [rescaleByTeichmuller, coeff_rescale]
  congr 1
  simp only [Finsupp.prod, totalDegree, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

end RestrictedPowerSeriesFiniteSupport

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
