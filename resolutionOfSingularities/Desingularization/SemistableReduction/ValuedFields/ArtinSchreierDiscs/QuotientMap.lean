import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FrobeniusInverse
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

noncomputable def quotientMap (M M' : IntermediateField k K) (N : ℕ) (hq : ∀ h ∈ M, h ^ p ^ N ∈ M') : M →+* M' where
  toFun h := ⟨(h : K) ^ p ^ N, hq _ h.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_pow]
  map_zero' := by ext; simp [zero_pow (pow_ne_zero N hp.out.ne_zero)]
  map_add' a b := by ext; simp [add_pow_char_pow]

theorem quotientMap_val (M M' : IntermediateField k K) (N : ℕ) (hq : ∀ h ∈ M, h ^ p ^ N ∈ M') (h : M) :
    ((quotientMap M M' N hq h : M') : K) = (h : K) ^ p ^ N := rfl

end

theorem root_map {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p] {n : ℕ}
    (η : K →ₐ[k] P) (M M' : IntermediateField k K) (N : ℕ) (hq : ∀ h ∈ M, h ^ p ^ N ∈ M')
    (Φ0 : M' →ₐ[k] MvPowerSeries (Fin n) P) (hconst : ∀ h : M', constantCoeff (Φ0 h) = η h)
    (hcontr : ∀ (h : M') I, ‖coeff I (Φ0 h)‖ ≤ ‖η h‖) :
    ∃ R : M →ₐ[k] MvPowerSeries (Fin n) P, IsContraction (⊥ : IntermediateField k M) (η.comp M.val) R ∧
      ∀ (h : M) (h' : M'), (h' : K) = (h : K) →
        R h = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (Φ0 h') := by
  set f : M →+* MvPowerSeries (Fin n) P :=
    (MvPowerSeries.map (frobeniusInverse (p := p) (R := P) N)).comp (Φ0.toRingHom.comp (quotientMap M M' N hq)) with hf
  have hfrob : ∀ x : P, frobeniusInverse (p := p) N (x ^ p ^ N) = x := fun x => by
    rw [← iterateFrobenius_def]; exact frobeniusInv_frobenius N x
  have hfrob2 : ∀ x : P, (frobeniusInverse (p := p) N x) ^ p ^ N = x := fun x => by
    rw [← iterateFrobenius_def]; exact frobenius_frobeniusInv N x
  have hcomm : ∀ c : k, f (algebraMap k M c) = algebraMap k (MvPowerSeries (Fin n) P) c := by
    intro c
    have e1 : quotientMap M M' N hq (algebraMap k M c) = algebraMap k M' (c ^ p ^ N) := by
      ext; simp [quotientMap_val, map_pow]
    simp only [hf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, e1, AlgHom.commutes,
      MvPowerSeries.algebraMap_apply, map_pow]
    rw [MvPowerSeries.map_C, ← map_pow, hfrob2]
  let R : M →ₐ[k] MvPowerSeries (Fin n) P := { f with commutes' := hcomm }
  have hR : ∀ h : M, R h = MvPowerSeries.map (frobeniusInverse (p := p) (R := P) N) (Φ0 (quotientMap M M' N hq h)) :=
    fun h => rfl
  refine ⟨R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    rw [hR, MvPowerSeries.constantCoeff_map, hconst, quotientMap_val, map_pow, hfrob]
    rfl
  · intro h I
    rw [hR, coeff_map]
    have h1 := hcontr (quotientMap M M' N hq h) I
    rw [quotientMap_val, map_pow, norm_pow] at h1
    set x := coeff I (Φ0 (quotientMap M M' N hq h))
    rw [← hfrob2 x, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (pow_ne_zero N hp.out.ne_zero)).1 h1
  · intro b hb
    rw [IntermediateField.mem_bot] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  · intro h h' hh
    have e : quotientMap M M' N hq h = h' ^ p ^ N := Subtype.ext (by simp [quotientMap_val, hh])
    rw [hR, e, map_pow, map_pow, expand_eq_pow (p := p) N]

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
