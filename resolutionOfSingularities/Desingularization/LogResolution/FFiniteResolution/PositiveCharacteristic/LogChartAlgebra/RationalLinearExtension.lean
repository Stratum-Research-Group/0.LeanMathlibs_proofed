import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PolyhedralConeDuality
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

lemma zsmul_mem_of_nonneg {M : Type*} [AddCommGroup M] {S : AddSubmonoid M} {k : ℤ} {x : M} (hk : 0 ≤ k)
    (hx : x ∈ S) : k • x ∈ S := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [natCast_zsmul]
  exact S.nsmul_mem hx n

def ratLinearExtension {r : ℕ} (u : (Fin r → ℤ) →+ ℚ) : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
  ∑ l, u (Pi.single l 1) • LinearMap.proj l

lemma ratLinearExtension_apply {r : ℕ} (u : (Fin r → ℤ) →+ ℚ) (y : Fin r → ℚ) :
    ratLinearExtension u y = ∑ l, u (Pi.single l 1) * y l := by
  simp [ratLinearExtension]

lemma ratLinearExtension_intCast {r : ℕ} (u : (Fin r → ℤ) →+ ℚ) (x : Fin r → ℤ) :
    ratLinearExtension u (fun l => (x l : ℚ)) = u x := by
  rw [ratLinearExtension_apply]
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : Pi.single l (x l) = (x l) • (Pi.single l (1:ℤ) : Fin r → ℤ) := by
    ext m
    by_cases h : m = l
    · subst h; simp
    · simp [h]
  rw [hs, map_zsmul, zsmul_eq_mul, mul_comm]

lemma exists_pos_nat_mul_eq_intCast {r : ℕ} (y : Fin r → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ z : Fin r → ℤ, ∀ l, (z l : ℚ) = d * y l := by
  classical
  refine ⟨∏ l, (y l).den, Finset.prod_pos fun l _ => (y l).den_pos,
    fun l => (∏ k ∈ Finset.univ.erase l, ((y k).den : ℤ)) * (y l).num, fun l => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun k => (y k).den) (Finset.mem_univ l)]
  push_cast
  rw [← Rat.mul_den_eq_num (y l)]
  ring

lemma exists_nonneg_sum_eq_of_farkasLemma (hF : FarkasLemma) {r : ℕ} {ι : Type} [Fintype ι] (φ : ι → ((Fin r → ℤ) →+ ℤ))
    (u : (Fin r → ℤ) →+ ℚ) (hu : ∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x) :
    ∃ c : ι → ℚ, (∀ i, 0 ≤ c i) ∧ ∀ x, u x = ∑ i, c i * (φ i x : ℚ) := by
  classical
  let e := Fintype.equivFin ι
  let φq : ι → (Fin r → ℤ) →+ ℚ := fun i => (Int.castAddHom ℚ).comp (φ i)
  have key : ∀ (v : (Fin r → ℤ) →+ ℚ) (y : Fin r → ℚ) (d : ℕ) (z : Fin r → ℤ), 0 < d →
      (∀ l, (z l : ℚ) = d * y l) → ratLinearExtension v y = v z / d := by
    intro v y d z hd hz
    have hyz : (fun l => (z l : ℚ)) = (d : ℚ) • y := by ext l; simp [hz]
    have h := ratLinearExtension_intCast v z
    rw [hyz, map_smul, smul_eq_mul] at h
    rw [eq_div_iff (by positivity), ← h]
    ring
  obtain ⟨c, hc0, hc⟩ := hF r (Fintype.card ι) (fun k => ratLinearExtension (φq (e.symm k))) (ratLinearExtension u) (by
    intro y hy
    obtain ⟨d, hd, z, hz⟩ := exists_pos_nat_mul_eq_intCast y
    have hdq : (0:ℚ) < d := by exact_mod_cast hd
    have hz' : ∀ i, 0 ≤ φ i z := by
      intro i
      have h1 := hy (e i)
      rw [key _ y d z hd hz] at h1
      simp only [Equiv.symm_apply_apply, φq, AddMonoidHom.coe_comp, Function.comp_apply,
        Int.coe_castAddHom] at h1
      rcases div_nonneg_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h3⟩
      · exact_mod_cast h2
      · exact absurd h3 (not_le.mpr hdq)
    rw [key u y d z hd hz]
    exact div_nonneg (hu z hz') hdq.le)
  refine ⟨fun i => c (e i), fun i => hc0 _, fun x => ?_⟩
  have h := congrArg (fun L => L (fun l => (x l : ℚ))) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ratLinearExtension_intCast, smul_eq_mul] at h
  rw [h, ← e.sum_comp (fun k => c k * φq (e.symm k) x)]
  simp [φq]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation
