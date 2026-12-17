import Mathlib
import Foliation.Curves.GaloisCharts.AdjoinRootAndUnityEtale
import Foliation.Curves.GlobalStep.SeidenbergIntegralClosure

namespace Foliation.Curves.GaloisCharts
open Statement.CompleteModels GlobalStep Polynomial

universe u

theorem integralClosure_away_etale {A L Af : Type u} [CommRing A] [Field L] [Algebra A L] [CommRing Af] [Algebra A Af]
    [Algebra Af L] [IsScalarTower A Af L] (f : A) [IsLocalization.Away f Af] (hfu : IsUnit (algebraMap A L f))
    (het : Algebra.Etale Af (integralClosure Af L)) :
    (Localization.awayMap (algebraMap A (integralClosure A L)) f).Etale := by
  let ι' : integralClosure A L →+* integralClosure Af L :=
    { toFun := fun x => ⟨x.1, (show IsIntegral A x.1 from x.2).tower_top⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (integralClosure A L) (integralClosure Af L) := ι'.toAlgebra
  have : IsScalarTower (integralClosure A L) (integralClosure Af L) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A (integralClosure A L) (integralClosure Af L) :=
    IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext (by
      simp [ι', RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply A Af L]))
  have : IsLocalization.Away (algebraMap A L f) L :=
    IsLocalization.away_of_isUnit_of_bijective L hfu Function.bijective_id
  have hloc : IsLocalization.Away (algebraMap A (integralClosure A L) f) (integralClosure Af L) :=
    IsLocalization.Away.integralClosure (R := A) (S := L) (Rf := Af) (Sf := L) f
  let e : Localization.Away (algebraMap A (integralClosure A L) f) ≃ₐ[integralClosure A L] integralClosure Af L :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A (integralClosure A L) f)) _ _
  let e0 : Localization.Away f ≃ₐ[A] Af := IsLocalization.algEquiv (Submonoid.powers f) _ _
  have hcomp : (e.toRingHom).comp (Localization.awayMap (algebraMap A (integralClosure A L)) f) =
      (algebraMap Af (integralClosure Af L)).comp e0.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext x
    simp only [RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    exact IsScalarTower.algebraMap_apply A Af L x
  have hetB : (algebraMap Af (integralClosure Af L)).Etale := RingHom.etale_algebraMap.2 het
  have heq : Localization.awayMap (algebraMap A (integralClosure A L)) f =
      (e.symm.toRingHom).comp ((algebraMap Af (integralClosure Af L)).comp e0.toRingHom) := by
    rw [← hcomp]; ext y; simp
  rw [heq]
  refine RingHom.Etale.stableUnderComposition ((algebraMap Af (integralClosure Af L)).comp e0.toRingHom)
    e.symm.toRingHom ?_ (RingHom.Etale.of_bijective e.symm.bijective)
  exact RingHom.Etale.stableUnderComposition e0.toRingHom (algebraMap Af (integralClosure Af L))
    (RingHom.Etale.of_bijective e0.bijective) hetB

theorem integralClosureEtaleWhereEquationUnit : IntegralClosureEtaleWhereEquationUnit.{u} := by
  intro k K L _ _ _ _ _ _ _ _ A hAfg hAfr hAic m G g ζ hch P hP hGP hGiP
  obtain ⟨-, -, hm, hgm, hζ, hadj, -⟩ := hch
  obtain ⟨a, b, hb, hGab⟩ := hGP
  obtain ⟨c, d, hd, hGcd⟩ := hGiP
  have hne : ∀ x : A, x ∉ P → x ≠ 0 := fun x hx h => hx (h ▸ P.zero_mem)
  let f : A := b * d
  have hf : f ∉ P := fun h => (hP.mem_or_mem h).elim hb hd
  have hf0 : f ≠ 0 := hne f hf
  refine ⟨f, hf, ?_⟩
  have hM : Submonoid.powers f ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hM
  have : IsIntegrallyClosed (Localization.Away f) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers f) hM
  have hAL : ∀ x : A, algebraMap A L x = algebraMap K L (x : K) := fun x => rfl
  have hALinj : Function.Injective (algebraMap A L) := by
    intro x y h; rw [hAL, hAL] at h; exact Subtype.ext ((algebraMap K L).injective h)
  have hfu : IsUnit (algebraMap A L f) := by
    rw [isUnit_iff_ne_zero]; intro h; exact hf0 (hALinj (h.trans (_root_.map_zero _).symm))
  let _ : Algebra (Localization.Away f) L := (IsLocalization.Away.lift f hfu).toAlgebra
  have htow : IsScalarTower A (Localization.Away f) L :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.lift_eq f hfu x).symm)
  have hAfL : ∀ x : A, algebraMap (Localization.Away f) L (algebraMap A _ x) = algebraMap A L x :=
    fun x => (IsScalarTower.algebraMap_apply A (Localization.Away f) L x).symm
  have hAfinj : Function.Injective (algebraMap (Localization.Away f) L) := by
    show Function.Injective (IsLocalization.Away.lift f hfu)
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers f)]
    intro x y
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      (IsLocalization.injective (Localization.Away f) hM).eq_iff, hALinj.eq_iff]

  have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmAf : IsUnit (m : Localization.Away f) := by
    have h1 : IsUnit (algebraMap A (Localization.Away f) (algebraMap k A (m : k))) :=
      ((isUnit_iff_ne_zero.2 hmk).map (algebraMap k A)).map _
    simpa using h1

  have hfU : IsUnit (algebraMap A (Localization.Away f) f) := IsLocalization.Away.algebraMap_isUnit f
  have hbU : IsUnit (algebraMap A (Localization.Away f) b) :=
    isUnit_of_mul_isUnit_left (y := algebraMap A _ d) (by rw [← _root_.map_mul]; exact hfU)
  have hdU : IsUnit (algebraMap A (Localization.Away f) d) :=
    isUnit_of_mul_isUnit_right (x := algebraMap A _ b) (by rw [← _root_.map_mul]; exact hfU)
  have hinvL : ∀ (u : (Localization.Away f)ˣ), algebraMap (Localization.Away f) L ↑u⁻¹ =
      (algebraMap (Localization.Away f) L ↑u)⁻¹ := fun u => map_units_inv _ u
  let Gf : Localization.Away f := algebraMap A _ a * ↑hbU.unit⁻¹
  let Hf : Localization.Away f := algebraMap A _ c * ↑hdU.unit⁻¹
  have hGf : algebraMap (Localization.Away f) L Gf = algebraMap K L G := by
    simp only [Gf, _root_.map_mul, hinvL, IsUnit.unit_spec, hAfL, hAL, hGab, div_eq_mul_inv, map_inv₀]
  have hHf : algebraMap (Localization.Away f) L Hf = algebraMap K L G⁻¹ := by
    simp only [Hf, _root_.map_mul, hinvL, IsUnit.unit_spec, hAfL, hAL, hGcd, div_eq_mul_inv, map_inv₀]
  obtain ⟨g', G'', hg'm, hG''u, hgmem⟩ : ∃ g' : L, ∃ G'' : Localization.Away f,
      g' ^ m = algebraMap (Localization.Away f) L G'' ∧ IsUnit G'' ∧
      g ∈ Algebra.adjoin (Localization.Away f) ({g', ζ} : Set L) := by
    by_cases hG0 : G = 0
    · refine ⟨1, 1, by simp, isUnit_one, ?_⟩
      have : g = 0 := by
        rw [hG0, _root_.map_zero] at hgm; exact pow_eq_zero_iff hm.ne' |>.1 hgm
      rw [this]; exact Subalgebra.zero_mem _
    · refine ⟨g, Gf, by rw [hgm, hGf], isUnit_iff_exists_inv.2 ⟨Hf, ?_⟩, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
      apply hAfinj
      rw [_root_.map_mul, hGf, hHf, ← _root_.map_mul, mul_inv_cancel₀ hG0, _root_.map_one, _root_.map_one]

  let S : Subalgebra k L := Algebra.adjoin k (Set.range (algebraMap A L) ∪ {g, ζ})
  have hSfrac := fractionField_eq_top_of_base_and_generators (K := K) S ({g, ζ} : Set L) (fun x => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAfr x
      refine ⟨algebraMap A L ⟨a, ha⟩, Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩),
        algebraMap A L ⟨b, hb⟩, Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩), ?_, ?_⟩
      · rw [hAL]; exact (_root_.map_ne_zero _).2 hb0
      · rw [hAL, hAL, map_div₀])
    (fun z hz => ⟨z, Algebra.subset_adjoin (Or.inr hz), 1, S.one_mem, one_ne_zero, (div_one z).symm⟩) hadj
  have hSsub : ∀ z ∈ S, z ∈ Algebra.adjoin (Localization.Away f) ({g', ζ} : Set L) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | hx
      · rw [← hAfL]; exact Subalgebra.algebraMap_mem _ _
      · rcases hx with rfl | hx
        · exact hgmem
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    | algebraMap r =>
      have e : algebraMap k L r = algebraMap A L (algebraMap k A r) := by
        rw [hAL, IsScalarTower.algebraMap_apply k K L]; rfl
      rw [e, ← hAfL]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  have hgen : ∀ x : L, ∃ a ∈ Algebra.adjoin (Localization.Away f) ({g', ζ} : Set L),
      ∃ b ∈ Algebra.adjoin (Localization.Away f) ({g', ζ} : Set L), b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hSfrac x
    exact ⟨a, hSsub a ha, b, hSsub b hb, hb0, e⟩
  have het : Algebra.Etale (Localization.Away f) (integralClosure (Localization.Away f) L) :=
    adjoinRootAndUnityEtaleIntegralClosure _ L hAfinj m hmAf G'' hG''u g' ζ hg'm hζ.pow_eq_one hgen
  exact integralClosure_away_etale f hfu het

end Foliation.Curves.GaloisCharts
