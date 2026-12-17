import Desingularization.SemistableReduction.SeriesFamilies.PresentationFamilyLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

lemma laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]

lemma laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  simp only [laurentMonomial, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

lemma laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  simp only [laurentMonomial, Pi.smul_apply, nsmul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

lemma laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomial e (Pi.single i 1) = e i := by
  unfold laurentMonomial
  rw [Fintype.prod_eq_single i]
  · simp
  · intro l hl; simp [hl]

lemma laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

lemma exists_sub_eq_of_mem_closure {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x : Fin r → ℤ}
    (hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ))) : ∃ a ∈ Q, ∃ b ∈ Q, x = a - b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

lemma spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R :=
  (spanIn_subset_rad_of_subset (subset_rad_of_subset h)).trans rad_subset

lemma pull_eq_spanIn_of_dominates (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} (hW : F.IsNormalizedBlowupModel W)
    (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hR : IsLocalSubalgebra R)
    (hd : Desingularization.LogRegularModels.Dominates R R₀) : Desingularization.LogRegularModels.pullback F.X F.π R = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback F.X F.π R₀) := by
  have hov : LiesOver V F.X := fun R' hR' => (hM.var hW).2.2.1.1 R' (hVW.1 hR')
  rw [← hI.pull_pull F.var hVv hov hR ⟨R₀, hR₀, hd⟩]
  exact hI.pull_at hVv hR₀ hR hd

lemma pull_subset (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hV : NormalVarietyProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K}
    (hW : F.IsNormalizedBlowupModel W)
    (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) : Desingularization.LogRegularModels.pullback F.X F.π R₀ ⊆ R₀ := by
  have hWv := (hM.var hW).1
  have hWo : Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  exact (hI.at_pt hWo (hM.var hW).2.2.2.1.1 (hVW.1 hR₀)).1

end Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
