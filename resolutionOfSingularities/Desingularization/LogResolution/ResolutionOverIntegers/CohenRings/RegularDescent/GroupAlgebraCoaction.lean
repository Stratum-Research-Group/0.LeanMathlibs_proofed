import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradingFromCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.PerfectionFrobeniusRoots
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

theorem formalEtaleTarget_map_of_pow_eq_bot (p : ℕ) {B D : Type*} [CommRing B] [CommRing D] [Algebra B D] (c J : Ideal B) (M : ℕ)
    (hfg : c.FG) (hM : c ^ M = ⊥) (hp : (p : B) ∈ c) (hJ : J ≤ c) :
    FormalEtaleTarget p (c.map (algebraMap B D)) (J.map (algebraMap B D)) := by
  have hpow : (c.map (algebraMap B D)) ^ M = ⊥ := by
    rw [← Ideal.map_pow, hM, Ideal.map_bot]
  refine ⟨hfg.map _, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.isAdicComplete_of_pow_eq_bot _ M hpow, ⟨1, ?_⟩, Ideal.map_mono hJ,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.isAdicClosed_of_pow_eq_bot _ M hpow _⟩
  rw [pow_one]
  have hmem := Ideal.mem_map_of_mem (algebraMap B D) hp
  simpa using hmem

section

variable {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : G → σ) [GradedRing 𝒜]

noncomputable def coaction : R →+* AddMonoidAlgebra R G :=
  (DirectSum.toSemiring (fun l => (AddMonoidAlgebra.singleAddHom l).comp (AddSubmonoidClass.subtype (𝒜 l)))
    (by simp [AddMonoidAlgebra.one_def])
    (fun {i j} ai aj => by simp [single_mul_single])).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem coaction_of_mem {l : G} {a : R} (ha : a ∈ 𝒜 l) : coaction 𝒜 a = single l a := by
  simp only [coaction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have h1 : DirectSum.decomposeRingEquiv 𝒜 a = DirectSum.of (fun i => 𝒜 i) l ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  rw [h1, DirectSum.toSemiring_of]
  rfl

theorem ringHom_ext_of_homogeneous {X : Type*} [Semiring X] (f g : R →+* X) (h : ∀ (l : G) (a : R), a ∈ 𝒜 l → f a = g a) :
    f = g := by
  ext a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m => exact h _ _ m.2
  | add m m' hm hm' => rw [map_add, map_add, hm, hm']

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
