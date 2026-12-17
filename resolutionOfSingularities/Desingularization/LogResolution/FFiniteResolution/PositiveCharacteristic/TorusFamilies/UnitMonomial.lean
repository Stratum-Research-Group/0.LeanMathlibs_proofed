import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PresentationFamilyLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

lemma unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]

lemma unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  simp only [unitMonomial, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

lemma unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  simp only [unitMonomial, Pi.smul_apply, nsmul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul, zpow_natCast]

lemma unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  unfold unitMonomial
  rw [Fintype.prod_eq_single i]
  · simp
  · intro l hl
    simp [hl]

lemma unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

lemma exists_sub_of_mem_closure {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x : Fin r → ℤ}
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

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R :=
  (spanIn_subset_radicalIn (subset_radicalIn h)).trans radicalIn_subset

lemma pullback_eq_spanIn_of_dominates (hI : IdealSheafProperties k) (hM : ModelProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) (hVv : IsNormalSeparatedVariety V) {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) : pullback F.X F.π R = spanIn R (pullback F.X F.π R₀) := by
  have hov : LiesOver V F.X := fun R' hR' => (hM.var hW).2.2.1.1 R' (hVW.1 hR')
  rw [← hI.pull_pull F.var hVv hov hR ⟨R₀, hR₀, hd⟩]
  exact hI.pull_at hVv hR₀ hR hd

lemma pullback_subset (hI : IdealSheafProperties k) (hM : ModelProperties k) (hV : VarietyProperties k) {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (hW : F.IsNormalizedBlowup W)
    (hVW : IsOpenIn V W) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) : pullback F.X F.π R₀ ⊆ R₀ := by
  have hWv := (hM.var hW).1
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  exact (hI.at_pt hWo (hM.var hW).2.2.2.1.1 (hVW.1 hR₀)).1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToEquivariant
