import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isFiniteTypeOverZMod_of_finiteType {p : ℕ} {k A : Type u} [CommRing k] [CommRing A] (e : ZMod p →+* k)
    (he : Function.Surjective e) (f : k →+* A) (hf : f.FiniteType) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p A := by
  have h : (f.comp e).FiniteType := hf.comp (RingHom.FiniteType.of_surjective e he)
  let _ := (f.comp e).toAlgebra
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h
  exact ⟨n, g.toRingHom, hg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.specGlobalSectionsIso_inv_hom_hom_apply {R : Type u} [CommRing R] (y : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom y) = y := by
  rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isFiniteTypeOverZMod_sections {p : ℕ} [Fact p.Prime] (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)) (U : R.X.affineOpens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p Γ(R.X, U) := by
  have := R.lft
  have h := R.s.finiteType_appLE (U := ⊤) (isAffineOpen_top _) U.2 (by simp)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isFiniteTypeOverZMod_of_finiteType ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p))).inv.hom.comp
    (ULift.ringEquiv.symm : ZMod p ≃+* ULift.{u} (ZMod p)).toRingHom) ?_ _ h
  intro y
  refine ⟨ULift.ringEquiv ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p))).hom.hom y), ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.specGlobalSectionsIso_inv_hom_hom_apply y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isNoetherianRing_of_isFiniteTypeOverZMod {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p A) : IsNoetherianRing A := by
  obtain ⟨N, φ, hφ⟩ := hA
  exact isNoetherianRing_of_surjective _ _ φ hφ

section
variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ideal_affineBasicOpen_le (I J : X.IdealSheafData) (U : X.affineOpens) (f : Γ(X, U))
    (hf : ∀ a ∈ I.ideal U, f * a ∈ J.ideal U) :
    I.ideal (X.affineBasicOpen f) ≤ J.ideal (X.affineBasicOpen f) := by
  rw [← I.map_ideal (X.affineBasicOpen_le f), ← J.map_ideal (X.affineBasicOpen_le f), Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have hu : IsUnit ((X.presheaf.map (homOfLE (X.affineBasicOpen_le f)).op).hom f) :=
    X.toRingedSpace.isUnit_res_basicOpen f
  refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
  have hm := Ideal.mem_map_of_mem (X.presheaf.map (homOfLE (X.affineBasicOpen_le f)).op).hom (hf a ha)
  rw [map_mul] at hm
  exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ideal_eq_of_le_basicOpen (I J : X.IdealSheafData) (U : X.affineOpens) (f : Γ(X, U))
    (hIJ : ∀ a ∈ I.ideal U, f * a ∈ J.ideal U) (hJI : ∀ a ∈ J.ideal U, f * a ∈ I.ideal U) :
    ∀ W : X.affineOpens, W.1 ≤ X.basicOpen f → I.ideal W = J.ideal W := by
  intro W hW
  have hB : I.ideal (X.affineBasicOpen f) = J.ideal (X.affineBasicOpen f) :=
    le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ideal_affineBasicOpen_le I J U f hIJ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ideal_affineBasicOpen_le J I U f hJI)
  have hW' : W ≤ X.affineBasicOpen f := hW
  rw [← I.map_ideal hW', ← J.map_ideal hW', hB]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_uniform_multiplier {A : Type u} [CommRing A] {I J : Ideal A} (hI : I.FG) {P : Ideal A} [P.IsPrime]
    (h : ∀ a ∈ I, ∃ s ∉ P, s * a ∈ J) : ∃ s ∉ P, ∀ a ∈ I, s * a ∈ J := by
  classical
  obtain ⟨S, hS⟩ := hI
  have hgen : ∀ x : S, ∃ s ∉ P, s * (x : A) ∈ J := fun x => h x (hS ▸ Submodule.subset_span x.2)
  choose t ht ht' using hgen
  refine ⟨∏ x ∈ S.attach, t x, ?_, ?_⟩
  · intro hmem
    obtain ⟨x, -, hx⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact ht x hx
  · intro a ha
    rw [← hS] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      rw [← Finset.mul_prod_erase S.attach t (Finset.mem_attach _ ⟨x, hx⟩), mul_comm (t _), mul_assoc]
      exact J.mul_mem_left _ (ht' ⟨x, hx⟩)
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact J.add_mem hx hy
    · intro c x _ hx
      rw [smul_eq_mul, mul_left_comm]
      exact J.mul_mem_left c hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
