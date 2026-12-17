import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FiniteLocalBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBasePowerSeries
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def IsFiniteLocalBaseChangeHom {Λ Λ'' : Type u} (K : Type u) [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] (ψ : Λ'' →+* Λ) : Prop :=
  letI : Algebra Λ'' Λ := ψ.toAlgebra
  letI : Algebra Λ'' K := ((algebraMap Λ K).comp ψ).toAlgebra
  haveI : IsScalarTower Λ'' Λ K := IsScalarTower.of_algebraMap_eq' rfl
  IsFiniteLocalBaseChange Λ Λ'' K

structure FiniteBaseChangeDatum (p : CohenPowerSeriesBase.{u}) (K : Type u) [Field K] [Algebra (PowerSeriesBaseRing.{u} p) K] where
  b : CohenPowerSeriesBase.{u}
  ψ : PowerSeriesBaseRing.{u} b →+* PowerSeriesBaseRing.{u} p
  hp : b.p = p.p
  hyp : IsFiniteLocalBaseChangeHom K ψ
  ht : ∀ i, ψ (b.parameters i) ∈ IsLocalRing.maximalIdeal (PowerSeriesBaseRing.{u} p)

namespace FiniteBaseChangeDatum
variable {p : CohenPowerSeriesBase.{u}} {K : Type u} [Field K] [Algebra (PowerSeriesBaseRing.{u} p) K] (d : FiniteBaseChangeDatum p K)

@[reducible] noncomputable def baseAlgebra : Algebra (PowerSeriesBaseRing.{u} d.b) (PowerSeriesBaseRing.{u} p) := d.ψ.toAlgebra

@[reducible] noncomputable def fieldAlgebra : Algebra (PowerSeriesBaseRing.{u} d.b) K := ((algebraMap (PowerSeriesBaseRing.{u} p) K).comp d.ψ).toAlgebra

theorem isScalarTower : @IsScalarTower (PowerSeriesBaseRing.{u} d.b) (PowerSeriesBaseRing.{u} p) K d.baseAlgebra.toSMul _ d.fieldAlgebra.toSMul :=
  letI := d.baseAlgebra
  letI := d.fieldAlgebra
  IsScalarTower.of_algebraMap_eq' rfl

theorem isFiniteLocalBaseChange : @IsFiniteLocalBaseChange (PowerSeriesBaseRing.{u} p) (PowerSeriesBaseRing.{u} d.b) K _ _ _ _ d.baseAlgebra d.fieldAlgebra d.isScalarTower := d.hyp

theorem faithfulSMul : @FaithfulSMul (PowerSeriesBaseRing.{u} d.b) K d.fieldAlgebra.toSMul :=
  letI := d.baseAlgebra
  letI := d.fieldAlgebra
  haveI := d.isScalarTower
  (faithfulSMul_iff_algebraMap_injective _ _).2 d.isFiniteLocalBaseChange.inj

end FiniteBaseChangeDatum

namespace BaseChangeDatum

theorem finite_of_finite_comp_quotientKer {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] (ψ : Λ'' →+* Λ)
    (hfin : ((Ideal.Quotient.mk (RingHom.ker (algebraMap Λ K))).comp ψ).Finite) :
    letI : Algebra Λ'' K := ((algebraMap Λ K).comp ψ).toAlgebra
    ∃ g : Finset Λ, ∀ c : Λ, algebraMap Λ K c ∈
      Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' (g : Set Λ)) := by
  classical
  let _ : Algebra Λ'' K := ((algebraMap Λ K).comp ψ).toAlgebra
  let _ : Algebra Λ'' (Λ ⧸ RingHom.ker (algebraMap Λ K)) :=
    ((Ideal.Quotient.mk (RingHom.ker (algebraMap Λ K))).comp ψ).toAlgebra
  have hf : Module.Finite Λ'' (Λ ⧸ RingHom.ker (algebraMap Λ K)) := hfin
  obtain ⟨G, hG⟩ := hf.fg_top
  refine ⟨G.image Quotient.out, fun c => ?_⟩
  have key : ∀ y ∈ Submodule.span Λ'' (G : Set (Λ ⧸ RingHom.ker (algebraMap Λ K))),
      RingHom.kerLift (algebraMap Λ K) y ∈
        Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' ((G.image Quotient.out : Finset Λ) : Set Λ)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      apply Submodule.subset_span
      refine ⟨Quotient.out y, Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, hy, rfl⟩), ?_⟩
      have : y = Ideal.Quotient.mk _ (Quotient.out y) := (Ideal.Quotient.mk_out y).symm
      conv_rhs => rw [this]
      exact (RingHom.kerLift_mk _ _).symm
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : RingHom.kerLift (algebraMap Λ K) (a • x) = a • RingHom.kerLift (algebraMap Λ K) x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
      rw [this]; exact Submodule.smul_mem _ _ hx
  have := key (Ideal.Quotient.mk _ c) (by rw [hG]; trivial)
  rwa [RingHom.kerLift_mk] at this

end BaseChangeDatum

theorem nonempty_finiteBaseChangeDatum_of_natCast_ne_zero (p : CohenPowerSeriesBase.{u}) (K : Type u) [Field K] [Algebra (PowerSeriesBaseRing.{u} p) K] (hp : ((p : ℕ) : K) ≠ 0) :
    Nonempty (FiniteBaseChangeDatum p K) := by
  have hq : (RingHom.ker (algebraMap (PowerSeriesBaseRing.{u} p) K)).IsPrime := RingHom.ker_isPrime _
  have hpq : ((p.p : ℕ) : PowerSeriesBaseRing.{u} p) ∉ RingHom.ker (algebraMap (PowerSeriesBaseRing.{u} p) K) := by
    rw [RingHom.mem_ker, map_natCast]; exact hp
  obtain ⟨d, ψ, hloc, hinj, hfin⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cohenFinite_mixedCharacteristic p.p p.κ p.O p.hO p.m0 _ hq hpq
  obtain ⟨e, sb, hsb⟩ := CohenStructureAndGRings.CohenStructureTheorem.existsFinitePBasis p.p p.κ p.ffin
  obtain ⟨_, red, s, φ, -, hB⟩ := existsFrobeniusLiftBasePowerSeries p.p p.κ e sb hsb p.O p.hO d
  refine ⟨⟨⟨p.p, p.O, p.κ, p.hO, d, red, e, s, φ, hB, p.ffin⟩, ψ, rfl, ?_, ?_⟩⟩
  · letI : Algebra (MvPowerSeries (Fin d) p.O) (PowerSeriesBaseRing.{u} p) := ψ.toAlgebra
    letI : Algebra (MvPowerSeries (Fin d) p.O) K := ((algebraMap (PowerSeriesBaseRing.{u} p) K).comp ψ).toAlgebra
    haveI : IsScalarTower (MvPowerSeries (Fin d) p.O) (PowerSeriesBaseRing.{u} p) K := IsScalarTower.of_algebraMap_eq' rfl
    refine (⟨hloc, ?_, BaseChangeDatum.finite_of_finite_comp_quotientKer ψ hfin⟩ : IsFiniteLocalBaseChange (PowerSeriesBaseRing.{u} p) (MvPowerSeries (Fin d) p.O) K)
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (injective_iff_map_eq_zero _).1 hinj
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    exact hx
  · intro i
    haveI := hloc
    apply map_nonunit ψ
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp [CohenPowerSeriesBase.parameters]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
