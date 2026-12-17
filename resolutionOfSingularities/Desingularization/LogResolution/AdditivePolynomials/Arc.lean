import Desingularization.LogResolution.AdditivePolynomials.MonomialSumEvaluation
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped NNReal

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  (S : ValuedFieldEmbeddingSetting k K v p)

noncomputable def codRestrictEmbedding : K →+* S.affinoidRing := S.η.toRingHom.codRestrict S.affinoidRing S.hL

lemma coe_codRestrictEmbedding (g : K) : ((codRestrictEmbedding S g : S.affinoidRing) : S.P) = S.η g := rfl

lemma coefficientField_le_affinoidRing : S.K'.toSubring ≤ S.affinoidRing := S.aff.2.2.1

lemma algebraMap_mem_affinoidRing (c : k) : algebraMap k S.P c ∈ S.affinoidRing := coefficientField_le_affinoidRing S (S.le₁ (S.P₀_k c))

lemma scalar_mem_affinoidRing : S.lam ∈ S.affinoidRing := coefficientField_le_affinoidRing S (S.le₁ S.lam_mem.1)

lemma scalar_mem_ambientSubfield : S.lam ∈ S.N := S.le₂ (scalar_mem_affinoidRing S)

variable {S}

noncomputable def arcRingHom (φ₀ : S.affinoidRing →+* PowerSeries S.P) : K →+* PowerSeries S.P :=
  ((PowerSeries.rescale S.lam⁻¹ : PowerSeries S.P →+* PowerSeries S.P)).comp (φ₀.comp (codRestrictEmbedding S))

lemma coeff_arcRingHom (φ₀ : S.affinoidRing →+* PowerSeries S.P) (g : K) (m : ℕ) :
    PowerSeries.coeff m (arcRingHom φ₀ g) = S.lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ (codRestrictEmbedding S g)) := by
  simp [arcRingHom, PowerSeries.coeff_rescale]

noncomputable def arc (φ₀ : S.affinoidRing →+* PowerSeries S.P)
    (hfix : ∀ c : k, φ₀ ⟨_, algebraMap_mem_affinoidRing S c⟩ = PowerSeries.C (algebraMap k S.P c)) :
    K →ₐ[k] PowerSeries S.P :=
  { arcRingHom φ₀ with
    commutes' := fun c => by
      ext m
      have e : codRestrictEmbedding S (algebraMap k K c) = ⟨_, algebraMap_mem_affinoidRing S c⟩ := Subtype.ext (by simp [coe_codRestrictEmbedding])
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [coeff_arcRingHom, e, hfix, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs with h
      · subst h; simp
      · simp }

lemma arc_apply (φ₀ : S.affinoidRing →+* PowerSeries S.P) hfix (g : K) : arc φ₀ hfix g = arcRingHom φ₀ g := rfl

lemma norm_coeff_arc_mul_pow (φ₀ : S.affinoidRing →+* PowerSeries S.P) hfix (g : K) (m : ℕ) :
    ‖PowerSeries.coeff m (arc φ₀ hfix g)‖ * ‖S.lam‖ ^ m = ‖PowerSeries.coeff m (φ₀ (codRestrictEmbedding S g))‖ := by
  rw [arc_apply, coeff_arcRingHom, norm_mul, norm_pow, norm_inv]
  have : ‖S.lam‖ ≠ 0 := norm_ne_zero_iff.2 S.lam_mem.2
  rw [← one_div, mul_right_comm, one_div_pow, one_div_mul_cancel (pow_ne_zero _ this), one_mul]

lemma arcPoint_arc (φ₀ : S.affinoidRing →+* PowerSeries S.P) hfix (b : S.P) (g : K) :
    arcPoint (arc φ₀ hfix) b g = evalSeries (φ₀ (codRestrictEmbedding S g)) (b / S.lam) := by
  unfold arcPoint evalSeries
  congr 1; ext m
  rw [arc_apply, coeff_arcRingHom, div_pow]
  ring

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
