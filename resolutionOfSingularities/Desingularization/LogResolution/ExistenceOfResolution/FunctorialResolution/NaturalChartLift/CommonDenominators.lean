import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.Defs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.CommonDenominators
section

universe u

section
variable {p : ℕ} [Fact p.Prime] {n nB l : ℕ} {S : Type u} [CommRing S] {SB : Type u} [CommRing SB]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ} {S₁ : Type u} [CommRing S₁]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.restrictionAway_surjective (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁) (g : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g = 1) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g hg) := by
  intro w
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact ⟨_, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection_structureMap]⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.denominatorIdeal {O F : Type*} [CommRing O] [CommRing F] [Algebra O F] (w : F) : Ideal O where
  carrier := {y | ∃ x : O, w * algebraMap O F y = algebraMap O F x}
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨x', hx'⟩
    exact ⟨x + x', by rw [map_add, mul_add, hx, hx', map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    exact ⟨c * x, by rw [smul_eq_mul, map_mul, map_mul, mul_left_comm, hx]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_denominator_mapping_to_one {O F Q : Type*} [CommRing O] [CommRing F] [Algebra O F] [CommRing Q] (e : O →+* Q)
    (he : Function.Surjective e) (w : F)
    (h : ∀ (u : Ideal Q) [u.IsPrime], ∃ x y : O, y ∉ u.comap e ∧ w * algebraMap O F y = algebraMap O F x) :
    ∃ y x : O, e y = 1 ∧ w * algebraMap O F y = algebraMap O F x := by
  have htop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.denominatorIdeal (O := O) w ⊔ RingHom.ker e = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hker : RingHom.ker e ≤ M := le_trans le_sup_right hle
    haveI : (M.map e).IsPrime := Ideal.map_isPrime_of_surjective he hker
    obtain ⟨x, y, hy, hxy⟩ := h (M.map e)
    apply hy
    rw [Ideal.comap_map_of_surjective _ he, sup_eq_left.mpr]
    · exact le_trans le_sup_left hle ⟨x, hxy⟩
    · exact le_trans (fun z hz => by simpa using hz) hker
  have h1 : (1 : O) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.denominatorIdeal (O := O) w ⊔ RingHom.ker e := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨x, hx⟩ := ha
  refine ⟨a, x, ?_, hx⟩
  have : e (a + b) = 1 := by rw [hab, map_one]
  rwa [map_add, RingHom.mem_ker.mp hb, add_zero] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_common_denominator {O F Q : Type*} [CommRing O] [CommRing F] [Algebra O F] [CommRing Q] (e : O →+* Q)
    (he : Function.Surjective e) (W : Finset F)
    (h : ∀ w ∈ W, ∀ (u : Ideal Q) [u.IsPrime], ∃ x y : O, y ∉ u.comap e ∧ w * algebraMap O F y = algebraMap O F x) :
    ∃ hh : O, e hh = 1 ∧ ∀ w ∈ W, ∃ y x c : O, hh = y * c ∧ w * algebraMap O F y = algebraMap O F x := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨1, map_one e, by simp⟩
  | @insert a W haW ih =>
    obtain ⟨h0, he0, hW⟩ := ih (fun w hw => h w (Finset.mem_insert_of_mem hw))
    obtain ⟨y, x, hy1, hyx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_denominator_mapping_to_one e he a (h a (Finset.mem_insert_self _ _))
    refine ⟨y * h0, by rw [map_mul, hy1, he0, one_mul], fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨y, x, h0, rfl, hyx⟩
    · obtain ⟨y', x', c, hc, h'⟩ := hW w hw
      exact ⟨y', x', y * c, by rw [hc]; ring, h'⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.CommonDenominators
